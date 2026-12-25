# 第八十四章　光滑复 Monge–Ampère 算子与比较原理

多重次调和函数的复 Hessian 是半正定矩阵。除了计算它的迹以确定 Laplace 算子，还可以考察它的行列式，测量所有复方向的弯曲怎样共同贡献体积。当某个复方向完全平坦时，行列式会消失；因此这是一种与线性 Laplace 算子很不同的非线性测量。本章先在光滑情形建立归一化、行列式的序关系和比较原理，为后面研究带奇点的多重次调和势提供可计算的基础。

## 84.1　从复 Hessian 到体积形式

令 $D\subset\mathbb C^n$ 为域，$u\in C^2(D,\mathbb R)$，定义
$$
 \mathcal D u=\frac{i}{2\pi}\partial\bar\partial u,\qquad
 \mathrm{MA}(u)=(\mathcal D u)^n.
\tag{84.1}
$$
这里 $dV$ 为标准实 $2n$ 维体积。若 $H_u=(u_{z_j\bar z_k})$，在一点酉对角化 $H_u$ 后，$\mathcal D u$ 成为 $\sum_j(\lambda_j/\pi)\,dx_j\wedge dy_j$。展开 $n$ 次外积，只有互异的指标贡献非零项；酉变换保持 $dV$，故
$$
 \mathrm{MA}(u)=\frac{n!}{\pi^n}\det H_u\,dV.
\tag{84.2}
$$
当 $u$ 多重次调和时，所有 $\lambda_j\ge0$，这是非负测度；严格多重次调和时其密度处处为正。注意这是点态二阶导数的计算，本章不将 (84.1) 的外积直接用于不光滑的势。

若半正定 Hermitian 矩阵 $A\le B$（即 $B-A$ 半正定），则 $\det A\le\det B$。当 $A$ 正定时，$A^{-1/2}BA^{-1/2}$ 的每一个特征值至少为 $1$，其行列式至少为 $1$，乘回 $\det A$ 即得结论。一般情形对 $A+\eta I,B+\eta I$ 使用刚才的论证，然后令 $\eta\downarrow0$。另因每个非负特征值加 $\eta>0$ 后均严格增加并成为正数，有 $\det(A+\eta I)>\det A$，包括 $A$ 退化的情形。

## 84.2　点态比较和 Dirichlet 唯一性

**命题 84.1。** 设 $D$ 有界，$u,v\in C(\overline D)\cap C^2(D)$ 均多重次调和，且
$$
 \left.u\right|_{\partial D}\le \left.v\right|_{\partial D},
 \qquad\det H_u\ge\det H_v\quad\text{于 }D.
\tag{84.3}
$$
则 $u\le v$ 于 $D$。

**证明。** 固定 $M>\sup_{z\in D}\|z\|^2$，令 $u_\eta=u+\eta(\|z\|^2-M)$，$\eta>0$。边界仍有 $u_\eta\le v$，并且 $\det H_{u_\eta}>\det H_v$，因为 $H_{u_\eta}=H_u+\eta I$。若 $u_\eta-v$ 取正值，它在紧闭包上的最大值只能在内部达到。在这个最大点上，沿任意复直线的 Laplacian 非正，故 $H_{u_\eta}\le H_v$。两者均半正定，由行列式单调性得到 $\det H_{u_\eta}\le\det H_v$，矛盾。因此 $u_\eta\le v$，令 $\eta\downarrow0$ 即得。证毕。

若两个满足上述正则性的多重次调和函数在边界有相同的连续值，并有相同的 Monge–Ampère 密度，对双方交换顺序使用命题即得唯一性。这只给出已有解的唯一性，不保证任意密度和边界值的解存在。

## 84.3　正则比较集上的积分比较

设 $u,v$ 光滑且多重次调和于 $D$，$\Omega=\{u<v\}\Subset D$ 的边界光滑，并且 $0$ 是 $u-v$ 在 $\partial\Omega$ 上的正则值。记 $w=u-v$，则 $w<0$ 于 $\Omega$，$w=0$ 于边界。定义闭 $(n-1,n-1)$ 形式
$$
 T=\sum_{j=0}^{n-1}(\mathcal D u)^j
                     \wedge(\mathcal D v)^{n-1-j}.
$$
两个二次形式可交换，故 $\mathrm{MA}(u)-\mathrm{MA}(v)=\mathcal D w\wedge T$。取 $d^c=i(\bar\partial-\partial)$，于是 $dd^c=2i\partial\bar\partial$，$\mathcal D w=dd^c w/(4\pi)$。由 $dT=0$ 和 Stokes 定理，
$$
 \int_\Omega(\mathrm{MA}(u)-\mathrm{MA}(v))
       =\frac1{4\pi}\int_{\partial\Omega}d^c w\wedge T .
\tag{84.4}
$$

检查右侧符号：取外单位法向 $\nu$，标准复结构 $J$ 下，$d^c w=-dw\circ J$。因 $w$ 在边界恒为零、内侧为负，$dw=\lambda\nu^*$，其中 $\lambda>0$。边界切空间有 $J\nu$ 和实 $2n-2$ 维复切空间；边界取外法向优先的定向时，先放 $J\nu$、再放复切空间的正复定向即得正向。于是 $d^cw(J\nu)=\lambda$，而在复切空间上 $d^cw=0$。$T$ 限制到复切空间是非负的顶次形式：每一个半正定 $(1,1)$ 形式可分解成非负系数的秩一形式，任取 $n-1$ 个秩一因子的乘积，其顶次系数是对应复行列式模平方与非负常数的乘积。因此边界积分非负，得到
$$
       \int_{\{u<v\}}\mathrm{MA}(v)
                 \le\int_{\{u<v\}}\mathrm{MA}(u).
$$
这条积分原理控制整个比较集上的质量，而非单点。此处的证明明确使用了相对紧、边界光滑及正则水平条件；更一般的比较原理需要另外处理极限和测度。

## 习题

<div data-mb-exercise="ch84-ex01">

**练习 84.1。** 设 $F$ 为域 $D\subset\mathbb C^n$ 上的全纯函数，计算 $u=|F|^2$ 的复 Hessian，并证明当 $n\ge2$ 时 $\mathrm{MA}(u)=0$。

</div>

<div data-mb-exercise="ch84-ex02">

**练习 84.2。** 设 $u(z)=\sum_{j=1}^n\lambda_j|z_j|^2$，$\lambda_j\ge0$。求 $\mathrm{MA}(u)$ 在多圆盘 $\{|z_j|<R_j\}$ 上的总质量。

</div>

<div data-mb-exercise="ch84-ex03">

**练习 84.3。** 在球 $\{\|z\|<R\}$ 上求多重次调和的光滑函数 $u$，使 $\mathrm{MA}(u)=(n!/\pi^n)\lambda\,dV$（常数 $\lambda\ge0$），且 $u$ 在边界为零。证明其在命题 84.1 的正则性类别中唯一。

</div>

<div data-mb-exercise="ch84-ex04">

**练习 84.4。** 在 $\mathbb C^n$ 取 $u=\|z\|^2-1$、$v=(\|z\|^2-1)/2$。确定比较集并分别计算两者在该集上的 Monge–Ampère 质量，验证积分比较方向。

</div>

<div data-mb-exercise="ch84-ex05">

**练习 84.5。** 设 $A$ 半正定，核维数 $m>0$，其余特征值 $\mu_1,\ldots,\mu_{n-m}>0$。求 $\det(A+\eta I)$ 当 $\eta\downarrow0$ 的最低次非零项，包括 $m=n$ 的情形。

</div>

[本章习题解答](SOLUTIONS.md#第八十四章)
