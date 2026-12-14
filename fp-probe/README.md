# 浮点矩阵乘法探测（临时分支，跑完即删）

只读随机数据，不装任何东西。需要 numpy，以及 PyTorch（CUDA 或 MPS）或 MLX。

- Windows + NVIDIA：`python probe_matmul.py --device cuda`
- Mac（PyTorch）：`python3 probe_matmul.py --device mps`
- Mac（MLX）：`python3 probe_matmul.py --device mlx`

结果写到本目录下的 `probe-<device>.json`。比值 ≤ 1 表示该容差类接受全部输出。
