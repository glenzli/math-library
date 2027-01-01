# Approximation theory — Ch.77 exact deterministic weighted noise gain convolution

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete lines 79–84 only.

- 79–84 theorem h-c52e35b99d1d8562: 整数加权稀疏的实际公共节点实噪声下，准确误差恒等式与最坏绝对值δT，其中真实T为合并权重绝对和并等于归一层计数b与系数绝对值的加权预算卷积。 使用同一已验证真实iRule/iGrid/iWeight及其实权重祖先xGain与x_error_identity，逐不同公共节点给实际一次实噪声，误差是真实实加权和的复数嵌入；由真实符号赋值δ·sign达到最大值（零权重点任择符号）。实际加权层互斥分割，每层按真实唯一最小坐标层j再次分割；正确的未加权指数mLevel j给出每格实际绝对权重，累计真实节点数恰为iB w q而不是2^(−q)乘层总数，得到T的精确有限卷积并可反转下标。仅L79–84，不宣称后续归一极限。
