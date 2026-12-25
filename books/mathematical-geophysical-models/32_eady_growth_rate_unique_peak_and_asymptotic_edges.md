# 第三十二章　既然一整段波数都失稳，哪一种波长长得最快

知道短波会在某处停止指数增长，还不足以解释为什么常见的数学计算会挑出一个中间的尺度：无限长波也长得很慢，中间是否可能有两个差不多快的峰？本章先把上下边界的相互作用写成一个二阶矩阵，用它区分指数与代数增长，再证明 Eady 的增长率峰确实唯一。最后把无量纲峰值换回波长和增长时间。

## 32.1　两个边界浮力怎样互相反馈

沿用[上一章](31_eady_baroclinic_modes_boundary_buoyancy_and_exact_cutoff.md)的 $\chi=k NH/f_0$、$U_0=\Lambda H$，只讨论内部扰动位涡为零的分量。对固定 $k$ 的水平 Fourier 模态，用 $p_\pm(t)=\psi_z(\pm H,t)$ 表示两侧浮力（差一个常数 $f_0$），将水平相位略去。因为内部满足 $\psi_{zz}=\alpha^2\psi$，$\alpha=\chi/H>0$，给定两个边界导数可以唯一恢复内部。由偶、奇分量得到
$$
 \begin{pmatrix}\psi(H)\\\psi(-H)\end{pmatrix}
  =\frac1\alpha
  \begin{pmatrix}\coth(2\chi)&-\operatorname{csch}(2\chi)\\
                  \operatorname{csch}(2\chi)&-\coth(2\chi)\end{pmatrix}
  \begin{pmatrix}p_+\\p_-\end{pmatrix}.
 \tag{32.1}
$$

**命题 32.1（边界演化和临界时的代数增长）。** 令
$$
 \mathsf A_\chi=
 \begin{pmatrix}
  1-\coth(2\chi)/\chi &\operatorname{csch}(2\chi)/\chi\\
  -\operatorname{csch}(2\chi)/\chi&-1+\coth(2\chi)/\chi
 \end{pmatrix}.
$$
则 $\partial_t p=-ik U_0\mathsf A_\chi p$；在 $\chi=\chi_c$ 时，无指数增长，但对部分初值有线性增长。

**证明。** 将 (32.1) 代入 (31.2) 的 Fourier 表示 $\partial_t p_\pm=-ik[U(\pm H)p_\pm-\Lambda\psi(\pm H)]$ 即得。矩阵平方为 $\mathsf A_\chi^2=(C^2)I$，其中 $C^2=1-2\coth(2\chi)/\chi+1/\chi^2$，因为 $\coth^2 u-\operatorname{csch}^2u=1$。在截断处 $C^2=0$，而非对角项仍不为零，所以 $\mathsf A_{\chi_c}$ 是非零平方为零的矩阵。此时解为 $p(t)=(I-ikU_0t\mathsf A_{\chi_c})p(0)$。若初值不在矩阵核中，线性项非零；若在核中，则保持不变。$\square$

大 $\chi$ 时，非对角反馈随 $e^{-2\chi}$ 变小，回到近似独立的两条边界波。是否有增长不靠“耦合强不强”一句判断，而由带有正负号的两个反馈乘积与对角传播共同确定。

## 32.2　增长率有且只有一个内部峰

在失稳区间 $0<\chi<\chi_c$ 内，定义
$$
 G(\chi)=2\chi\coth(2\chi)-\chi^2-1,\qquad
 \sigma(k)=k\operatorname{Im}c=\frac{f_0\Lambda}{N}\sqrt{G(\chi)} .
 \tag{32.2}
$$
注意优化的是 $\sigma$，不是 $\operatorname{Im}c$。前者还多一个随尺度变化的 $k$。

**定理 32.2（增长率的唯一峰值）。** $G$ 在 $(0,\chi_c)$ 内恰有一个临界点 $\chi_m$，且是严格最大点。数值上 $\chi_m\simeq0.80306$，$\sqrt{G(\chi_m)}\simeq0.30982$。

**证明。** 写 $t=2\chi$，有
$$
 G'(\chi)=2t\left[J(t)-\tfrac12\right],\qquad
 J(t)=\frac{\coth t-t\operatorname{csch}^2t}{t}
      =\frac{\sinh(2t)-2t}{t[\cosh(2t)-1]} .
$$
分子、分母除以 $t^3$ 后，用 $x=t^2$ 展成正系数幂级数。第 $j$ 项的系数比为 $[2^{2j+3}/(2j+3)!]/[2^{2j+2}/(2j+2)!]=2/(2j+3)$，严格递减。对幂级数的商求导，合并索引 $i,j$ 与 $j,i$，每个 $i>j$ 的系数符号由两个系数比之差决定，严格为负；求导和合并在紧区间内由绝对收敛保证。因此 $J$ 严格下降。它的零端极限是 $2/3$，无穷端极限为零，所以 $J(t)=1/2$ 恰有一个正解。又 $G$ 在失稳区内为正且两端趋零，临界点必在该区间内并为最大。给出的数值是对此一元方程求根并代回 (32.2) 所得。$\square$

## 32.3　长波一端线性抬起，短波一端按平方根关掉

靠近零波数，展开 $\coth$ 得 $G(\chi)=\chi^2/3-16\chi^4/45+O(\chi^6)$，故 $\sigma(k)\sim kU_0/\sqrt3$。尽管这个极限中的相速度虚部趋于正值 $U_0/\sqrt3$，乘上 $k$ 后的时间增长率趋零。另一端，由 (31.4) 可写
$$
 G(\chi)=(\coth\chi-\chi)(\chi-\tanh\chi).
$$
在 $\chi_c$ 有 $\coth\chi_c=\chi_c$ 及 $\tanh\chi_c=1/\chi_c$，所以
$$
 G(\chi)\sim \chi_c(\chi_c^2-1)(\chi_c-\chi)\qquad(\chi\uparrow\chi_c).
$$
这里利用了 $\operatorname{csch}^2\chi_c=\chi_c^2-1$。因此时间增长率以距离截断的平方根趋零。短波端并不是一条平坦的增长率曲线。

回到纯沿流波数，最优波长为 $2\pi NH/(f_0\chi_m)$，最大增长率约为 $0.31 f_0\Lambda/N$。这些量属于常分层、常剪切、刚性上下盖且无 $\beta$ 的理想线性模型；它们不是给任意实际天气过程的无条件预测。

## 习题

<div data-mb-exercise="ch32-ex01">

**32.1　从两个导数重建边界值。** 由 $\psi=A\cosh(\alpha z)+B\sinh(\alpha z)$ 与 $\psi_z(\pm H)=p_\pm$ 解出 $A,B$，推出 (32.1)，重点检查下边界交叉项的正号。

</div>

<div data-mb-exercise="ch32-ex02">

**32.2　长波时间增长与相速度增长不同。** 从 $u\coth u=1+u^2/3-u^4/45+O(u^6)$ 推导 $G$ 的前两项，给出 $\sigma(k)/k$ 与 $\sigma(k)$ 的不同极限。

</div>

<div data-mb-exercise="ch32-ex03">

**32.3　一个严格的单峰证明需要哪处符号。** 将 $J$ 写为 $t^2$ 的两个正系数幂级数之商，完整写出导数分子的双和，说明为什么不存在第二个驻点。

</div>

<div data-mb-exercise="ch32-ex04">

**32.4　短波截断不是所有振幅都静止。** 在 $\chi=\chi_c$，令 $p(0)=(1,0)^{\mathsf T}$，写出其边界演化并说明为何确有非零线性项。再找出一个初值方向使 $p(t)$ 不变。

</div>

<div data-mb-exercise="ch32-ex05">

**32.5　估算理想模型的时间、长度。** 取 $f_0=10^{-4}\,\mathrm{s}^{-1}$、$N=10^{-2}\,\mathrm{s}^{-1}$、$\Lambda=10^{-3}\,\mathrm{s}^{-1}$、$H=5\,\mathrm{km}$，估算最优波长、最大增长率及对应的一个 $e$ 倍增长时间。

</div>

[查看习题解答](SOLUTIONS.md#第三十二章)
