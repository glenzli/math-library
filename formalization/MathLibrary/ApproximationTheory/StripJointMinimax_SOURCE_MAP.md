# Approximation theory — Ch.68 joint minimax cutoff and exact endpoint rates

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Two exact groups: §68.4 second independent optimized joint bound (lines 100–116), paired ex4. Actual finite-data minimax over continuous algorithms, noise and sampling lower bounds, actual selected cutoff algorithm upper bound; zero noise exact sampling lower and C upper; maximal noise exact minimax M. Does not re-count earlier fixed cutoff lines71–98 or ex3. No claim for ex5. No shared entry change.

- 100–116 theorem h-ceb15da75395e6e4: 固定 0<b<a、M>0、0≤δ≤M、m>0，选择真实 K=min(m−1,⌊log(M/δ)/a⌋) 或 δ=0 时 m−1，得到原联合 minimax 率下界 exp(−(a−b)) J 和上界 2C_ab J，J=max(M^(1−θ)δ^θ,M exp(−m(a−b)))。 完整对应原文第68.4第二个独立联合估计100–116；复用已验真闭矩形 worst、minimax、固定截断算法及两种下界，目标不是假定误差标量；明确算法本身达到上界。固定截断源71–98不重复计。
- 138–142 exercise h-01e92f797570943b: 证明所选 K<m 与 K≤L，真实噪声放大界和两种截断分支，δ=0 时精确采样下界及更紧 C_ab 上界，δ=M 时 L=K=0、噪声率=M、第一项≤M且精确 minimax=M。 原配答所有参数分支、等号和边界；联合上界与两点下界复用同模块的完整实际 minimax 定理。δ=M 的 ceil 见证就是常值 M，真实零输出上界已验。
