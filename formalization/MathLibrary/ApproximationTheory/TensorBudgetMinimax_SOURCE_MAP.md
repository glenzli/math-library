# Approximation theory — Ch.70 anisotropic budget minimax

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Source lines109–115 and exercise5 lines143–147, answer3833–3837. Actual integer budget infimum, constant-scale rate, explicit threshold with rounding loss, and exact 2D numerical example with all noise regimes. No shared entry change.

- 109–115 theorem h-e828df7e81a83777: 真实正整数张量网格预算集合的 minimax 为在固定网格真实全算法 infimum 之外再取网格 infimum；充分预算 T≥max a_i 时，原 max(δ,M exp(−T)) 的下界常数1/2、上界常数(1+C)exp(max a_i) 均与预算无关；明确 T=(P∏a_i)^(1/d) 及噪声 log(M/δ) 阈值和整数损失。 原正整数预算下实际 floor 达到上界；所有允许网格取得共同下界，不假定任意采样点或自适应。δ>0、M≥δ 的对数等价及取整常数后的真实噪声主导上下界。
- 143–147 exercise h-6bb4bc56b7f67d28: 真实 d=2 向量(1/2,2)，P=100，T=10，正整数下取整(20,5)，两种各100点，指数(10,10)与(5,20)、最小10和5；无噪声尺度相差 exp(5)，高/中/低噪声三段精确 max 值，真实两种网格 minimax 同阶显式常数。 精确实际网格、有限极值、原公式；比较的是原题理论量级，不把常数未优化的上下界伪称精确最坏误差比。
