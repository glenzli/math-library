# Approximation theory — Ch.72 actual equal-sided full tensor versus sparse grid at common point budget

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent complete source object line99; no new exercise counted.

- 99–99 theorem h-c84b745548a28bfc: 在同一真实混合代数 Fourier 函数类下，等边 n 点全坐标张量的实际网格含 n^d 个互异点，单方向最低非零混叠频率 n；真实全张量规则最坏误差夹于 2^(−s) M n^(−s) 与显式 C_(d,s) M n^(−s)。对d>1、M>0,s>1，实际稀疏固定规则最坏误差归一到全张量预算速率趋零，充分大L下比所有 n^d≤N_L 的等边全张量规则最坏误差严格小。 复用真实已验 TensorStripTrapezoid 几何采样/单位根正交而换到原 mixed Fourier 类，精确混叠重索引、可和与多指标乘积主控，单轴首混叠模式达下界；Mathlib 对数幂小o 和此前实际 sparse xWorst/rN 双边式，严格同预算比较。N_L 指全部预定真实点，不声称有效权重最少点数或任意算法下界。
