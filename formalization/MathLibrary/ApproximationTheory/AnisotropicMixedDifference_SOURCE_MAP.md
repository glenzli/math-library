# Approximation theory — Ch.73 anisotropic algebraic mixed Fourier class, tensor differences and full Exercise1

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent source lines7–19; exercise1 lines147–151 and complete answer4027–4045.

- 7–19 theorem h-c52c993284f9a29f: 逐方向s_i>1的真实混合代数Fourier系数类，真实绝对一致收敛并恢复归一积分；实际 dyadic D_l 对原乘积主控精确给出 M·∏max(1+2ζ(s_i),2^(s_i+1)ζ(s_i))·2^(−Σ s_i l_i)。 复用真正逐方向 zW、已验 y_uniform_layer 与实际 mD/mResponse，按一般坐标乘积绝对和及逐项交换，所有方向指数可以不同，不偷换为统一指数。
- 147–151 exercise h-dc5c05376e7eb9a8: 完整配答：每方向加权差值矩的显式 ζ 常数、真实乘积模式响应、真实差值张量指数和上界、全层级几何绝对可和、真实矩形望远镜和与逐频零/非零极限、由实际 Fourier 系数绝对可和换极限，完整差值和精确等于真实归一积分。 逐方向 s_i 直接产生各自几何衰减；实际矩形、真实 nTensorQ 和模式极限复用已验基础，在 anisotropic hClass 下重新证明主控收敛及全张量绝对和目标积分。
