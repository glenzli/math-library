# 第七章　双尺度梯度分解与强正确子

展开以后，一个有界向量场可以留下几乎任意的胞内形状，但温度梯度没这么自由。围绕一个小胞走一圈，真正的梯度来自同一个势函数；极限的微观部分也必须保留这个约束。本章先找出恰好哪些向量场能当作梯度的双尺度极限，再把这一描述放回椭圆方程。得到的单胞方程和第五章的结果相同，却还多给一条信息：怎样把宏观梯度中丢掉的胞内摆动加回去，并在不假定宏观解光滑的情况下得到全局的强范数近似。

## 7.1 宏观梯度之外，还能留下什么

仍取第六章的整胞网格。空间 $H^1_{\rm per,0}(Y)$ 是周期 $H^1$ 函数中胞均值为零的子空间。使用 $L^2(\Omega;H^1_{\rm per,0}(Y))$ 表示对宏观变量平方可积、对胞内变量具有一阶平方可积导数的函数；不要求对 $x$ 求导。均值为零的约束是对几乎处处的 $x$ 施加的。

**定理 7.1（梯度的双尺度分解）。** 设 $(u_N)$ 在 $H^1_0(\Omega)$ 中有界，沿某个子列 $u_N\rightharpoonup u$ 于 $H^1_0(\Omega)$，且 $\mathcal U_N\nabla u_N\rightharpoonup Z$ 于乘积 $L^2$。则存在唯一 $u_1\in L^2(\Omega;H^1_{\rm per,0}(Y))$，使
$$
Z(x,y)=\nabla_x u(x)+\nabla_y u_1(x,y).
\tag{7.1}
$$
此外 $\|\nabla_y u_1\|_2=\|Z-\nabla_xu\|_2$，且 $\|u_1\|_2\le(2\pi)^{-1}\|\nabla_yu_1\|_2$。

**证明。** 普通弱极限是胞平均，由定理 6.7 得 $\int_Y Z(x,y)\,\mathrm dy=\nabla_xu(x)$。记余项 $G=Z-\nabla_xu$。首先证明 $G$ 在胞内与每个光滑周期的无散场正交。取此类 $b(y)$ 和 $\varphi\in C_c^\infty(\Omega)$，链式法则给 $\operatorname{div}_x b(y_N(x))=0$：用周期延拓写作 $b(Nx)$，格面处没有跳项。分部积分得
$$
\int_\Omega \nabla u_N\cdot\varphi b(y_N)
=-\int_\Omega u_N\,\nabla\varphi\cdot b(y_N).
$$
由第五章证明中的网格平均紧性，在这个弱收敛子列上 $u_N$ 强收敛于 $L^2(\Omega)$；若不强收敛，反证取子列再用紧性，强极限仍是 $u$。故右边通过命题 6.5、公式 (6.2) 收敛到 $-\int_\Omega u\nabla\varphi\cdot\int_Y b$；左边用测试判据 (6.3) 取极限。再在右边对宏观变量分部积分，得到 $\int_{\Omega\times Y}\varphi G\cdot b=0$。

接着在胞变量用 Fourier 基。记 $\widehat G_\ell(x)=\int_Y G(x,y)e^{-2\pi i\ell\cdot y}\,\mathrm dy$，频率 $\ell\in\mathbb Z^d$。均值条件给 $\widehat G_0=0$。对每个 $\ell\ne0$，用 $\ell^\perp$ 的一组实基向量分别乘 $\cos(2\pi\ell\cdot y)$ 和 $\sin(2\pi\ell\cdot y)$；这些场都无散。因为 $\varphi$ 任意，$\widehat G_\ell(x)$ 几乎处处平行于 $\ell$。所有这样的测试只需要可数个，故可在同一满测集上同时成立。定义
$$
\widehat{u_1}_{\,0}(x)=0,\qquad
\widehat{u_1}_{\,\ell}(x)=
\frac{\ell\cdot\widehat G_\ell(x)}{2\pi i|\ell|^2}
\quad(\ell\ne0).
$$
于是 $2\pi i\,\ell\,\widehat{u_1}_{\,\ell}=\widehat G_\ell$。由胞内 Parseval 恒等式后再对 $x$ 积分，有限 Fourier 部分和在 $L^2(\Omega;H^1(Y))$ 中 Cauchy，并给出梯度范数恒等和 $\|u_1\|_2$ 的上界。实值的 $G$ 给出共轭配对的系数，构造得到实值 $u_1$。若两个零均值势有相同梯度，其非零频率的系数都相同，零频率也同为零，故唯一。在 $d=1$ 时每个非零频率的垂直空间为零，控制全部来自零均值，这与一维零均值函数有周期原函数一致。

**命题 7.2（每个允许的极限都能产生）。** 给定 $u\in H^1_0(\Omega)$ 和 $u_1\in L^2(\Omega;H^1_{\rm per,0}(Y))$，存在 $u_N\in H^1_0(\Omega)$，使 $u_N\to u$ 于物理 $L^2$，并且
$$
\mathcal U_N\nabla u_N\longrightarrow\nabla_x u+\nabla_yu_1
\quad\text{于 }L^2(\Omega\times Y).
$$

**证明。** 先设 $u_1$ 是有限和 $\sum_j\varphi_j(x)\psi_j(y)$，其中 $\varphi_j$ 光滑且紧支撑，$\psi_j$ 光滑周期且零均值。令
$$
u_N(x)=u(x)+\frac1N\sum_j\varphi_j(x)\psi_j(y_N(x)).
$$
这些加项在宏观边界附近为零并在格面上按周期接合，故属于 $H^1_0$。函数差的 $L^2$ 范数为 $O(N^{-1})$。梯度的主项是 $\nabla u+\sum_j\varphi_j(x)\nabla_y\psi_j(y_N(x))$，其展开由 (6.2) 和命题 6.5 强收敛到目标；其余项每项保留 $N^{-1}$，范数趋零。

一般的 $u_1$ 可用这样的有限和逼近：先截断胞内 Fourier 级数，在 $H^1$ 权重下取有限部分，再用紧支撑光滑函数逼近每个宏观系数，实数情形可以取正弦和余弦。选第 $j$ 个逼近的空间范数误差小于 $1/j$，对该固定逼近选严格递增的阈值 $N_j$，使所有 $N\ge N_j$ 时上述函数差及梯度展开误差都小于 $1/j$。在 $N_j\le N<N_{j+1}$ 时使用第 $j$ 个逼近；有限多个初始项可取 $u$。误差总上界趋于零，给出结论。

## 7.2 两类测试把宏观方程和胞方程分开

沿用第四章的对称一致椭圆周期矩阵 $A(y)$，写 $\chi_i$ 为方向 $e_i$ 的零均值周期正确子，$P_i(y)=e_i+\nabla_y\chi_i(y)$。本节仍用固定 $f\in L^2(\Omega)$、零边界条件和 $\varepsilon_N=1/N$。微观弱方程是
$$
\int_\Omega A(y_N(x))\nabla u_N\cdot\nabla v=\int_\Omega f v
\qquad(v\in H^1_0(\Omega)).
$$
存在、唯一及统一能量界见命题 5.2。

**定理 7.3（椭圆方程的双尺度极限）。** 令 $u_0$ 为系数 $A_{\rm hom}$ 的宏观弱解。则整个族 $u_N$ 在 $H^1_0$ 中弱收敛、在 $L^2(\Omega)$ 中强收敛到 $u_0$，而 $\mathcal U_N\nabla u_N$ 弱收敛到
$$
Z(x,y)=\sum_{i=1}^d\partial_{x_i}u_0(x)P_i(y).
\tag{7.2}
$$
展开通量弱收敛到 $A(y)Z(x,y)$，物理空间中的弱通量极限为 $A_{\rm hom}\nabla u_0$。

**证明。** 先取一个收敛子列，利用第五章的紧性与第六章的等距界，并写出 (7.1) 的 $u,u_1$。微观通量展开为 $A(y)\mathcal U_N\nabla u_N$，所以弱收敛到 $A(y)(\nabla_x u+\nabla_yu_1)$。

在弱方程中先取固定的 $v\in H^1_0(\Omega)$，其梯度展开强收敛至 $\nabla v(x)$，故得到平均通量的宏观守恒。再取 $v_N=N^{-1}\varphi(x)\psi(y_N(x))$，其中 $\varphi\in C_c^\infty(\Omega)$，$\psi$ 光滑周期。右端趋零，而 $\mathcal U_N\nabla v_N$ 强收敛到 $\varphi(x)\nabla_y\psi(y)$，证明和命题 7.2 的有限和计算一样。故
$$
\int_{\Omega\times Y}\varphi(x)
A(y)\bigl(\nabla_xu(x)+\nabla_yu_1(x,y)\bigr)
\cdot\nabla_y\psi(y)\,\mathrm dx\,\mathrm dy=0.
$$
对周期测试先选可数个稠密的测试函数，例如正弦、余弦的有限有理线性组合，再用 $\varphi$ 的任意性，便在同一个满测集上得到对全部胞内测试成立的弱方程。第四章零均值胞问题是唯一的，且对输入方向线性，故 $u_1(x,y)=\sum_i\partial_{x_i}u(x)\chi_i(y)$。因此平均通量等于 $A_{\rm hom}\nabla u$，宏观守恒即定理给出的常系数方程。宏观解唯一，迫使一切可抽出子列的极限相同，分别用强范数偏差和弱测试配对的反证，就得到整列结论。普通弱通量由定理 6.7 取胞平均得到。

## 7.3 从能量相等得到全局强正确子

**推论 7.4（展开后的强梯度与强通量）。** 在定理 7.3 的假设下，$\mathcal U_N\nabla u_N\to Z$ 及 $\mathcal U_N[A(y_N)\nabla u_N]\to A(y)Z$ 都在乘积 $L^2$ 中强收敛。

**证明。** 微观方程用 $u_N$ 测试，能量为 $\int_\Omega f u_N\to\int_\Omega f u_0$。由胞方程，以 $\sum_i\partial_{x_i}u_0(x)\chi_i(y)$ 作胞内测试，可在几乎每个 $x$ 处将能量中的一个 $Z$ 换为 $\nabla_xu_0(x)$，故
$$
\int_{\Omega\times Y} Z\cdot A(y)Z
=\int_\Omega\nabla_xu_0\cdot A_{\rm hom}\nabla_xu_0=\int_\Omega f u_0.
$$
由定理 6.9 的等号情形和一致椭圆性，展开梯度强收敛。再乘固定有界的 $A(y)$ 便得展开通量强收敛。

强展开的极限是两个独立变量的函数；直接将其中的 $y$ 替换为 $y_N(x)$，可能把两个只有 $L^2$ 界的因子相乘，不能自动得到物理空间的良好重构。以宏观梯度的格平均作振幅就能避开这一点。

**推论 7.5（可在原区域读出的正确子）。** 用第六章的一变量平均 $E_N$，定义物理空间的重构场
$$
G_N^{\rm corr}(x)=\sum_{i=1}^d (E_N\partial_{x_i}u_0)(x)\,P_i(y_N(x)).
\tag{7.3}
$$
则 $G_N^{\rm corr}\in L^2(\Omega;\mathbb R^d)$，且 $\|\nabla u_N-G_N^{\rm corr}\|_{L^2(\Omega)}\to0$。进一步，
$$
\lim_{N\to\infty}\|\nabla u_N-\nabla u_0\|_{L^2(\Omega)}^2
=\int_{\Omega\times Y}\left|\sum_i\partial_{x_i}u_0(x)\nabla_y\chi_i(y)\right|^2.
\tag{7.4}
$$

**证明。** 平均振幅在每格为常数，$P_i\in L^2(Y)$，所以重构良定义，并且
$$
(\mathcal U_NG_N^{\rm corr})(x,y)=
\sum_i(E_N\partial_{x_i}u_0)(x)P_i(y).
$$
每个乘积的 $L^2$ 范数是两个因子范数的乘积；由 $E_N$ 的强逼近，上式强收敛到 $Z$。与推论 7.4 一起用展开等距，得到正确子误差趋零。对固定的 $\nabla u_0$，命题 6.5 给展开强收敛到 $\nabla u_0(x)$，故 $\mathcal U_N(\nabla u_N-\nabla u_0)\to Z-\nabla u_0(x)$，再用等距取范数极限得 (7.4)。

(7.3) 中的 $G_N^{\rm corr}$ 是近似梯度的向量场，不要求它本身是某个零边界函数的梯度。式 (7.4) 给出未校正梯度的真正残差读数；系数的胞内变化使右侧可能严格为正。相较第五章的振荡检验法，这里保持了完整的胞内梯度；相较练习 5.5，这条全局近似使用了整胞条件和格平均，却不再需要 $u_0$ 的内点光滑性。经典梯度双尺度分解和正确子可对照 [Allaire, *Homogenization and Two-Scale Convergence*，第 1、2 节](https://math.pku.edu.cn/teachers/litj/notes/MultiscaleModeling2019/SIAMJMathAnal_23_1482_Allaire.pdf)。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 在二维胞中，给定 $G(y)=(2,1)\cos(2\pi(y_1+y_2))$。将它分解为零均值周期势的梯度和一个无散场，算出后者的平方范数。用一个显式无散测试说明 $G$ 不可能单独作为式 (7.1) 中的余项。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 在二维取非零的 $\varphi\in C_c^\infty(\Omega)$，令 $u_N(x)=N^{-1}\varphi(x)\cos(2\pi N(x_1+2x_2))$。直接算出 $\mathcal U_N\nabla u_N$ 的强极限、物理梯度的普通弱极限和 $\lim_N\|\nabla u_N\|_2^2$。说明 $u_N\to0$ 于 $L^2$ 并不控制其梯度范数趋零。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 令二维分层矩阵为
$$
A(y_1)=\begin{pmatrix}a(y_1)&c(y_1)\\c(y_1)&b(y_1)\end{pmatrix},
$$
周期、有界、对称一致椭圆。尝试只依赖 $y_1$ 的胞正确子，使第一分量通量为常数，求 $A_{\rm hom}$ 的每个分量，并证明这个试探解满足完整的二维胞问题。对于前后半胞分别为 $\left(\begin{smallmatrix}2&1\\1&3\end{smallmatrix}\right)$ 与 $\left(\begin{smallmatrix}6&-1\\-1&2\end{smallmatrix}\right)$ 的情形，算出该矩阵及宏观方向 $(1,1)$ 的两个层内校正梯度。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** 一维周期系数在前、后半胞分别为 $2,6$，令给定的宏观梯度为 $p(x)=x-\tfrac12$。设 $P(y)=1+\chi'(y)$ 是单位方向校正因子，$R_N(x)=(E_Np)(x)P(y_N(x))$。计算 $\|\mathcal U_NR_N-p(x)P(y)\|_2^2$，并求 $R_N$ 的普通弱极限与 $\lim_N\|R_N-p\|_2^2$。为什么最后的读数与强正确子结论不冲突？

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5。** 把本章的固定热源换成 $f_N\rightharpoonup f$ 于 $L^2(\Omega)$。逐一检查定理 7.3 和推论 7.4、7.5 是否仍成立。特别地，若 $f_N=f+\sin(2\pi N x_1)$，求出它与热源固定为 $f$ 的微观解之差的梯度范数上界，显式写出尺度 $N$ 和椭圆常数 $\lambda$。

</div>
