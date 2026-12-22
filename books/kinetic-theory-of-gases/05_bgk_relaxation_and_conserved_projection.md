# 第五章　一个简化的碰撞项怎样只放松不守恒的部分

当两个速度分布的质量、动量和能量相同，第三章的碰撞可以改变它们的形状，却不能改变这三笔账。设计一个更容易计算的替代模型时，若直接把所有状态拉向同一个固定高斯，就会把原本应该守恒的量也改掉。正确的目标应当随当前的局域矩改变。本章先算出空间齐次的精确松弛，再将模型在平衡附近线性化，看看守恒怎样表现为一个正交投影。

## 5.1 目标不是预先钉死的

沿用式（4.3），$\mathcal M[f]$ 是与当前 $f$ 共享 $\rho,\rho u,E$ 的 Maxwell 密度。取常数 $\nu>0$，定义 BGK 模型
$$
\partial_t f+v\cdot\nabla_x f=\nu(\mathcal M[f]-f).
\tag{5.1}
$$
在速度空间有密度且质量为正时，中心平方矩若有限必给出 $\theta>0$：不然这个密度的全部质量就集中到了单个速度点。每个 $(t,x)$ 的三个碰撞矩恒等式直接由匹配成立：
$$
\int_{\mathbb R^d}\bigl(1,v,|v|^2/2\bigr)\nu(\mathcal M[f]-f)\,dv=0 .
$$
故只要正则性允许，第四章的式（4.2）也适用于它。它保留了这些宏观守恒关系，却不是在计算二体碰撞核。原模型名称来自 [Bhatnagar、Gross 与 Krook 的论文](https://doi.org/10.1103/PhysRev.94.511)；本章只取这里写明的单组分、无外力、常松弛率形式。

**命题 5.1（局域熵耗散）。** 对式（5.1）的正的光滑解，假设在每个紧的时空区域中，$f$ 有如式（3.5）的统一双侧 Gaussian 界，且 $|\partial_t f|+|\nabla_x f|\le C e^{-b|v|^2}$，其中 $C,b>0$。定义 $H(t,x)=\int f\log f\,dv$、$J_H(t,x)=\int v f\log f\,dv$。则
$$
\partial_t H+\nabla_x\cdot J_H
=-\nu\int (f-\mathcal M[f])(\log f-\log\mathcal M[f])\,dv
\le0 .
\tag{5.2}
$$
在某点耗散为零当且仅当其速度分布已等于匹配 Maxwell（几乎处处）。

**证明。** 双侧界保证 $\rho,\theta$ 在该紧区域内有正下界与有限上界，且 $u$ 有界：例如 $\int |v-u|^2f\,dv$ 用下界中的中心 Gaussian 控制，交叉项积分为零，只留下其二阶矩和一个非负的 $|u|^2$ 项。因此 $\mathcal M[f]$ 有统一的 Gaussian 衰减，$|\log f|,|\log\mathcal M[f]|$ 都至多按 $1+|v|^2$ 增长。这与导数界一起保证以下积分和求导合法。用 $1+\log f$ 乘式（5.1）后积分，左边正好是 $f\log f$ 的输运和积分。右侧的常数项积分为零。再注意 $\log\mathcal M[f]$ 关于 $v$ 是 $1,v,|v|^2$ 的线性组合，故 $\int (\mathcal M[f]-f)\log\mathcal M[f]\,dv=0$。把此项从右边去掉，得到式（5.2）。对正数 $a,b$，因对数严格增加，$(a-b)(\log a-\log b)\ge0$ 且只在 $a=b$ 时为零，给出等号条件。

在周期空间积分后，熵通量的散度消失，总 $H$ 不增。但局部的 $H(t,x)$ 还会随输运改变，即使式（5.2）成立，也不能在固定位置直接删去散度项。以下齐次模型的显式解恰好没有这项。

## 5.2 齐次情形有精确解

**定理 5.2（守恒决定整个松弛过程）。** 若 $f$ 与位置无关，初始密度 $f_0\ge0$ 的质量为正且二阶矩有限，令 $M_0=\mathcal M[f_0]$。则
$$
f_t=M_0+e^{-\nu t}(f_0-M_0)
\tag{5.3}
$$
是保持有限二阶矩的非负齐次解，且是在允许对这些矩在积分号内求导的解类中的唯一解。对同质量密度用 $D(f\|M_0)=\int M_0[(f/M_0)\log(f/M_0)-f/M_0+1]\,dv$，则
$$
\|f_t-M_0\|_{L^1_v}=e^{-\nu t}\|f_0-M_0\|_{L^1_v},\qquad
D(f_t\|M_0)\le e^{-\nu t}D(f_0\|M_0).
$$

**证明。** 齐次时由三个碰撞矩为零，解的匹配 Maxwell 一直是 $M_0$。方程便变成固定目标的一阶线性方程，给出唯一候选式（5.3）。反过来，该式是 $M_0,f_0$ 的凸组合，非负，保留其共同的矩，并直接满足齐次方程，所以确是解。第一条估计是把差取范数。对于第二条，令 $\Psi(r)=r\log r-r+1$（$r=0$ 取连续值），它凸且 $\Psi(1)=0$。写 $f_t/M_0=(1-e^{-\nu t})+e^{-\nu t}f_0/M_0$，逐点应用凸性并积分即得。右侧无穷大时不提供有限估计，但表达式没有相反符号的无穷量相减。

若 $f_0$ 已经与某个 Maxwell 匹配，这不等于 $f_0$ 本来就是 Maxwell。例如各方向的方差可以不均匀；式（5.3）会让中心二阶矩的非各向同性部分指数减小，却一直保留它的迹。对空间不均匀的问题，输运改变局域矩，不再能将每处的目标都冻结为时刻零的 $M_0$。

## 5.3 平衡附近的正交投影

用无量纲单位选参考平衡
$$
M_*(v)=(2\pi)^{-d/2}e^{-|v|^2/2},
\qquad
\langle g,h\rangle_*=\int_{\mathbb R^d}g(v)h(v)M_*(v)\,dv .
$$
考虑 $f_\varepsilon=M_*(1+\varepsilon g)$，这里 $g$ 是有界的实扰动，$|\varepsilon|$ 足够小，使 $f_\varepsilon\ge0$。记 $C(v)=|v|^2-d$，以及三个矩
$$
a=\langle g,1\rangle_*,\qquad b_i=\langle g,v_i\rangle_*\ (1\le i\le d),\qquad
z=\langle g,C\rangle_*.
$$
在空间不均匀时，固定 $(t,x)$ 计算这些矩，所以 $a,b,z$ 是场，$C$ 只依赖 $v$。

**命题 5.3（匹配 Maxwell 的一阶变化）。** 在 $L^2(M_*\,dv)$ 中，定义
$$
Pg=a+b\cdot v+\frac{z}{2d}C(v).
\tag{5.4}
$$
它是到 $\operatorname{span}\{1,v_1,\ldots,v_d,C\}$ 的正交投影，并且
$$
\frac{\mathcal M[f_\varepsilon]}{M_*}=1+\varepsilon Pg+o(\varepsilon)
\quad\text{于 }L^2(M_*\,dv).
$$
因此线性化的 BGK 右侧除以参考密度，就是 $-\nu(I-P)g$。

**证明。** 由 $f_\varepsilon$ 的矩，$\rho_\varepsilon=1+\varepsilon a$，$\rho_\varepsilon u_\varepsilon=\varepsilon b$，且
$$
d\rho_\varepsilon\theta_\varepsilon
=\int |v|^2 f_\varepsilon\,dv-\rho_\varepsilon|u_\varepsilon|^2
=d+\varepsilon(da+z)+O(\varepsilon^2).
$$
因此 $\rho_\varepsilon'=a,\ u_\varepsilon'=b,\ \theta_\varepsilon'=z/d$，这里的导数都取 $\varepsilon=0$。对 $\log\mathcal M[f_\varepsilon]$ 在平衡点 $\rho=1,u=0,\theta=1$ 作参数微分，分别给出 $a$、$b\cdot v$ 和 $(z/(2d))(|v|^2-d)$。参考点处密度比为 $1$，故密度比的导数相同。这个微分也在所说的加权平方空间中成立：在参数足够接近 $(1,0,1)$ 时，求导得到的项只比密度比多一些有界系数的速度多项式，且在 $\theta<2$ 的紧子区间内，密度比平方乘 $M_*$ 仍由一个可积 Gaussian 乘多项式统一控制。对差商用中值估计和支配收敛即可。

标准 Gaussian 的奇矩为零，且 $\langle v_i,v_j\rangle_*=\delta_{ij}$，故 $1,v_1,\ldots,v_d,C$ 彼此正交。$\|1\|_*^2=1$、$\|v_i\|_*^2=1$，而 $\|C\|_*^2=2d$，因为标准 Gaussian 单坐标的平方方差为 $3-1=2$，各坐标独立。因此式（5.4）正是正交投影公式；它也延拓到所有加权平方可积的扰动，不要求线性化变量自身始终有界。最后 $f_\varepsilon/M_*=1+\varepsilon g$，差的线性项给出 $\nu(Pg-g)$。

在齐次线性模型中，投影分量 $Pg$ 保持不变，正交余项以 $e^{-\nu t}$ 衰减。若保留输运，对周期空间中的光滑线性解
$$
\partial_t g+v\cdot\nabla_x g=-\nu(I-P)g,
$$
与 $g$ 取加权内积并在位置上积分，周期边界让输运项积分为零，得到
$$
\frac12\frac d{dt}\int\|g(x,\cdot)\|_*^2\,dx
=-\nu\int\|(I-P)g(x,\cdot)\|_*^2\,dx .
\tag{5.5}
$$
这条恒等式不给出全范数立刻同率衰减：即使 $Pg=g$ 在初始时处处成立，输运也可能把它送出投影空间；反过来，空间常量的投影分量就是不会衰减的守恒模式。以下习题可直接检验这一区别。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1（方向方差怎样追平）。** 在三维取质量 $1$、均值零、协方差 $\operatorname{diag}(4,1,1)$ 的 Gaussian 为齐次初值。求 $M_0$ 和任意时间的协方差，说明总能量与热流分别怎样变化。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2（另一个矩并不守恒）。** 在三维取两个中心各向同性 Gaussian 的等权混合作为质量为 $1$ 的齐次初值，一个分量的坐标方差为 $1$，另一个为 $3$。求 $\int |v|^2 f_t\,dv$ 和 $\int |v|^4f_t\,dv$，比较二阶矩和四阶矩随时间的行为。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3（实际算出三个投影）。** 在 $d\ge2$ 时，按式（5.4）求 $P(v_1^2)$、$P(v_1^2-v_2^2)$ 与 $P(|v|^4)$。推导所需的径向偶数矩，不仅给出最终公式。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4（小扰动的相对熵衰减）。** 设 $g$ 有界、$Pg=0$，齐次初始密度为 $M_*(1+\varepsilon g)$（$|\varepsilon|\|g\|_\infty\le1/2$）。求相对熵到二阶的展开，说明为什么二阶主项随 $e^{-2\nu t}$ 衰减，但这不把定理 5.2 的一般上界替换成同率的精确等式。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5（输运会造出非守恒部分）。** 在边长 $2\pi$ 的周期空间取初始线性扰动 $g_0(x,v)=\cos(kx_1)v_2$，其中 $k$ 为正整数、$d\ge2$。设有足够光滑的线性解，且在 $t=0$ 对加权平方范数可微。证明初始碰撞项为零，而 $(I-P)\partial_tg(0)\ne0$。若位置积分用归一化 Lebesgue 测度，计算 $\int\|(I-P)g(x,\cdot,t)\|_*^2\,dx$ 的首个非零小时间项。

</div>
