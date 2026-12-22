# 第十二章　闭流形的谱计数粗界与平方可积热核

上一章说明振型构成一组完整的基，却没有说在某个振动阈值以下会挤进多少个模式。这个数量不仅影响谱表的形状，还决定热演化能否把无穷多条模式的贡献合成一个可积分的核。本章用两种小格子做相反方向的估计：平均值太少，不能区分许多低能函数；而在不相交的小格里，又真的可以放下许多能量不高的函数。这样便能得到正确的维数次幂，并推出热半群、热迹和平方可积热核，暂不需要知道逐点热核的精确小时间公式。

## 12.1 能量和空间里的格子要配得上

沿用第十一章的闭黎曼流形、弱 Laplace 谱和本征系。写
$$
N_g(\Lambda)=\#\{j:\lambda_j\le\Lambda\},
$$
特征值按重数计入，等于阈值的项也计入。下面的估计是正确阶的**粗界**，不是 Weyl 主系数。

**定理 12.1（闭流形上计数的双边阶）。** 存在常数 $C_1,C_2>0$ 和 $\Lambda_0\ge1$，使对所有 $\Lambda\ge\Lambda_0$，
$$
C_1\Lambda^{d/2}\le N_g(\Lambda)\le C_2\Lambda^{d/2}.
\tag{12.1}
$$
还可选另一个常数 $C$ 使所有 $\Lambda\ge0$ 都有 $N_g(\Lambda)\le C(1+\Lambda)^{d/2}$。

**证明。** 对上界，记 $E_{\le\Lambda}=\operatorname{span}\{e_j:\lambda_j\le\Lambda\}$。对 $u\in E_{\le\Lambda}$，由 (11.4)，
$$
\|u\|_{H^1}\le \sqrt{1+\Lambda}\,\|u\|_2.
$$
选整数 $m$ 使 $m>C_0\sqrt{1+\Lambda}$，其中 $C_0$ 是 (11.2) 的误差常数，可以取超过右边的最小整数。若 $P_m u=0$，(11.2) 就给 $\|u\|_2\le (C_0/m)\sqrt{1+\Lambda}\|u\|_2$，故 $u=0$。所以 $P_m$ 在这个低能子空间上单射，$N_g(\Lambda)\le Jm^d\le C(1+\Lambda)^{d/2}$，其中 $J$ 是 (11.2) 的图卡数。

对下界，在单个坐标图中取一个闭包仍在图内的单位坐标立方体（允许固定缩放），分成 $m^d$ 个小格。在每个格中放入同一个非零的光滑紧支撑试探函数按比例缩小一份。每个函数的 $L^2$ 范数平方和能量，按欧氏积分分别缩放为 $m^{-d}$、$m^{2-d}$ 乘固定常数；黎曼度量和体积密度在所用坐标闭包上各有双边界，故各自的 Rayleigh 商至多 $C_3m^2$。不同试探函数的支撑不交，故没有混合项，它们张成一个维数 $m^d$、所有非零函数的 Rayleigh 商都至多 $C_3m^2$ 的空间。

若 $N_g(C_3m^2)<m^d$，这个空间会有非零向量正交于所有本征值不超过 $C_3m^2$ 的模式。用 (11.4)，它的 Rayleigh 商反而严格大于 $C_3m^2$，矛盾。所以 $N_g(C_3m^2)\ge m^d$。对足够大的 $\Lambda$，取 $m=\lfloor\sqrt{\Lambda/C_3}\rfloor$，使 $m\ge\frac12\sqrt{\Lambda/C_3}$，再用计数单调性即得下界。这里无需关心图卡彼此交叠的细节，也正因为未追踪这些细节，常数不能直接读作体积。

## 12.2 逐模态定义热演化

在 $L^2(M)$ 中定义自伴的非负算子 $A$，令其定义域为满足 $\sum_j\lambda_j^2|\langle f,e_j\rangle|^2<\infty$ 的 $f$，并规定
$$
Af=\sum_j\lambda_j\langle f,e_j\rangle_2 e_j.
$$
该算子显然对称；若 $h$ 属于伴随的定义域，分别以 $e_j$ 测试伴随关系，伴随值的系数必为 $\lambda_j\langle h,e_j\rangle_2$。它属于 $L^2$，说明 $h$ 也满足原定义域条件。因此它自伴。由 (11.4)，定义域包含在 $H^1(M)$，且对 $u$ 在定义域、$v\in H^1(M)$，有 $\langle Au,v\rangle_2=\mathcal E(u,v)$，即它实现的是相同的弱 Laplace 算子。

**命题 12.2（热半群和能量平滑）。** 对 $t\ge0$ 定义
$$
H_t f=\sum_j e^{-t\lambda_j}\langle f,e_j\rangle_2e_j.
\tag{12.2}
$$
则 $(H_t)$ 是 $L^2(M)$ 上强连续的自伴收缩半群；对 $t>0$，$H_t f$ 在 $A$ 的定义域中且 $\frac{\mathrm d}{\mathrm dt}H_tf=-AH_tf$ 于 $L^2$。并且
$$
\|\nabla H_t f\|_2\le(2et)^{-1/2}\|f\|_2 .
\tag{12.3}
$$

**证明。** 各模态的乘子是 $[0,1]$ 中的实数，故有收缩性和自伴性；相乘即给半群公式。对每个 $f$，用 Parseval 和 $\sum_j|\langle f,e_j\rangle|^2<\infty$，在固定有限项上取极限，再用统一上界控制尾项，得关于 $t$ 的强连续性。固定 $t_0>0$ 时，$\lambda e^{-t\lambda}$ 对 $t\ge t_0$ 有统一上界，因此 (12.2) 的有限部分和及其 $L^2$ 导数级数在 $t\ge t_0$ 上一致收敛，允许逐项求导，同时给出定义域条件。再用 (11.4)，
$$
\|\nabla H_t f\|_2^2=\sum_j\lambda_j e^{-2t\lambda_j}|\langle f,e_j\rangle_2|^2
\le \sup_{r\ge0}(r e^{-2tr})\|f\|_2^2.
$$
右侧的上确界为 $(2et)^{-1}$，由一变量求导可直接得到。

这里的热方程是能量意义的：对每个 $v\in H^1(M)$，有 $\langle\partial_t H_tf,v\rangle_2+\mathcal E(H_tf,v)=0$，且 $H_0f=f$。在 $L^2$ 中连续、正时间可微且满足该弱方程的解只有一个：用 $v=e_j$ 得每个系数满足同一个常系数标量微分方程，并用初值确定它。

**推论 12.3（热迹存在及正确阶）。** 对每个 $t>0$，$H_t$ 的迹
$$
Z_g(t)=\sum_j e^{-t\lambda_j}
$$
有限。存在 $t_0>0$ 和常数 $c_1,c_2>0$，使 $0<t\le t_0$ 时，$c_1t^{-d/2}\le Z_g(t)\le c_2t^{-d/2}$。

**证明。** 对每个 $\lambda_j\ge0$，
$$
e^{-t\lambda_j}=t\int_{\lambda_j}^\infty e^{-t\Lambda}\,\mathrm d\Lambda.
$$
用 Tonelli 将求和和积分交换，即 $Z_g(t)=t\int_0^\infty e^{-t\Lambda}N_g(\Lambda)\,\mathrm d\Lambda$，包括零模态。用定理 12.1 的上界，该积分总有限。若 $t\le1$，再换 $s=t\Lambda$，用 $(1+s/t)^{d/2}\le t^{-d/2}(1+s)^{d/2}$ 得短时上界。对于下界，每个 $\lambda_j\le1/t$ 的项至少为 $e^{-1}$，故 $Z_g(t)\ge e^{-1}N_g(1/t)$。选 $t$ 足够小以使用 (12.1)，即得下界。此处对迹的定义与算子迹一致，因为 (12.2) 在本征基中是非负且绝对可和的对角列。

## 12.3 不把乘积空间的零测集当作对角值

**定理 12.4（Hilbert–Schmidt 热核）。** 对每个 $t>0$，存在唯一的 $L^2(M\times M)$ 等价类 $K_t$ 作为 $H_t$ 的积分核，并有
$$
K_t(x,y)=\sum_j e^{-t\lambda_j}e_j(x)e_j(y)\quad\text{于 }L^2(M\times M),\qquad
\|K_t\|_{L^2(M\times M)}^2=Z_g(2t).
\tag{12.4}
$$
定义非负的 $L^1$ 函数
$$
b_t(x)=\int_M |K_{t/2}(x,y)|^2\,\mathrm dV_g(y).
\tag{12.5}
$$
则 $b_t(x)=\sum_j e^{-t\lambda_j}|e_j(x)|^2$ 几乎处处成立，且 $\int_M b_t\,\mathrm dV_g=Z_g(t)$。这里用的是半时热核的平方积分，没有给 $L^2$ 代表的逐点对角线值下定义。

**证明。** 张量 $e_j(x)e_j(y)$ 两两正交归一，乘子平方可和由推论 12.3 保证，故级数在乘积 $L^2$ 中收敛且有范数恒等式。若核 $K$ 只在 $L^2$ 中给出，其积分算子的 $L^2\to L^2$ 范数仍不超过 $\|K\|_{L^2(M\times M)}$：先对 $y$ 做 Cauchy–Schwarz，再对 $x$ 积分即可。有限部分和的积分算子正是热半群截断，传极限给 (12.4) 所述核。若两个平方可积核给同一算子，它们的差与每个张量 $e_i(x)e_j(y)$ 正交；这些张量在乘积空间完备（可对每个变量逐次应用完备性和 Fubini），故两核几乎处处相等。

再对半时展开。$\sum_j e^{-t\lambda_j}|e_j(x)|^2$ 非负，且由 Tonelli 积分为 $\sum_j e^{-t\lambda_j}=Z_g(t)<\infty$。对几乎所有 $x$，取相应的 $y$ 变量正交级数，它在 $L^2(M_y)$ 收敛，并由 Parseval 给其平方范数恰是这个和。所得可测的 $L^2$ 核与全空间的 $K_{t/2}$ 相同：对 $x$ 积分每个截断的 $y$ 尾部平方范数，恰为相应的热迹尾项，趋于零。故成立 (12.5) 和所述积分恒等式。

若半时核及整时核均有连续代表，热核半群给 $b_t(x)=K_t(x,x)$；但本章仅得到平方可积核，直接修改其对角线上有限甚至无穷多值都不会改变核的积分算子，因为对角集在乘积体积下测度为零。因此 (12.5) 才是当前正则性下合法的对角总质量读数。正时间的光滑核以及一般流形的点态热迹展开需要额外的椭圆正则性与局部构造，可见 [Canzani 的热算子讲义，第 6.4–6.6 节](https://www.math.stonybrook.edu/~bishop/classes/math638.F20/Canzani_Laplacian_Notes.pdf) 与 [Baudoin 的热半群讲义](https://fabricebaudoin.blog/2013/08/28/lecture-12-the-heat-semigroup-on-a-compact-riemannian-manifold/)。

## 习题

[查看本章题解](SOLUTIONS.md#第十二章)

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 若同一闭流形上的两个度量满足 $a^2g\le\widetilde g\le b^2g$，其中 $0<a\le b$，证明它们对应的本征值逐项满足
$$
a^d b^{-d-2}\lambda_j(g)\le\lambda_j(\widetilde g)
\le b^d a^{-d-2}\lambda_j(g).
$$
说明要如何从本征系恢复变分表述，并核对 $a=b$ 时与缩放公式一致。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 令 $P_0$ 为零模态投影，$c$ 是连通分支数，$\lambda_c$ 为首个正本征值。求 $\|(I-P_0)H_t\|_{2\to2}$ 的精确值，并在 $t\ge1/(2\lambda_c)$ 时求 $\|\nabla H_t\|_{L^2\to L^2(TM)}$ 的精确值。若 $\lambda_c$ 的重数为 $m_c$，证明 $\lim_{t\to\infty}e^{t\lambda_c}(Z_g(t)-c)=m_c$。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 不假设核有连续代表，证明平方可积热核满足
$$
K_{s+t}(x,z)=\int_M K_s(x,y)K_t(y,z)\,\mathrm dV_g(y)
\quad\text{于 }L^2(M\times M),\qquad s,t>0.
$$
先给一般平方可积核的乘积积分估计，再用有限谱和传极限。说明为什么不能借此把等式直接代入任意指定的 $z=x$。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 在长度为 $L$ 的圆上，用实正弦和余弦基证明 $b_t(x)$ 恒等于 $Z_g(t)/L$。若 $M$ 为长度 $L_1,L_2$ 的两个不相交的圆，求 $b_t$ 在各个分支上的长时极限，说明它为何通常不等于整个空间上的平均值。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 仅作为两张抽象非负谱表，取 $\lambda_n=n^{2/d}$ 和 $\widetilde\lambda_n=2n^{2/d}$，$n\ge1$，不要求它们来自流形。证明二者有相同的计数阶和热迹阶，却有不同的归一热迹极限 $\lim_{t\downarrow0}t^{d/2}Z(t)$，并求两个极限。它们说明只证明定理 12.1 的阶还缺什么？

</div>
