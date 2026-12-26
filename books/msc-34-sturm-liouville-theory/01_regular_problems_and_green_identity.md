# 第一章　正规分离边值问题与 Green 恒等式

两端固定的均匀弦可以用正弦函数求出每一个模态。若弦的密度或张力随位置而变，通常再也写不出正弦公式。然而，同一对端点条件仍让不同频率的模态正交，而且每个频率只能对应一条独立的模态。以左端固定为例，初始通量可以改变解的振幅，右端条件却只会在特定频率下成立。要说明这两件事，需要把端点值与端点通量同时放进二阶方程。

## 1.1 端点留下一条数据直线

固定实数 $a<b$。令 $p\in C^1([a,b],\mathbb R)$、$q,w\in C([a,b],\mathbb R)$，且对所有 $x\in[a,b]$，$p(x)>0$、$w(x)>0$。记等式左侧的微分表达式与带权表达式分别为

$$
\mathcal L u=-(p u')'+q u,\qquad A u=w^{-1}\mathcal L u.
$$

本册的解取 $u\in C^2([a,b],\mathbb C)$，端点导数按单侧解释。带权内积为 $\langle u,v\rangle_w=\int_a^b u(x)\overline{v(x)}w(x)\,dx$，对第一变量线性。因 $w$ 在紧区间上有正下界，它确实给出内积。称 $\lambda\in\mathbb C$ 为边值问题的特征值，若有非零解 $u$ 满足 $\mathcal L u=\lambda w u$ 及规定的端点条件。

每个端点 $e\in\{a,b\}$ 取实系数 $(\alpha_e,\beta_e)\ne(0,0)$，施加

$$
\alpha_e u(e)+\beta_e(pu')(e)=0. \tag{1.1}
$$

它们称为分离边界条件，因为每条等式只使用一个端点的数据。$\beta_e=0$ 是 Dirichlet 条件 $u(e)=0$；$\alpha_e=0$ 是 Neumann 条件 $(pu')(e)=0$。每个条件把该端点的数据 $(u(e),(pu')(e))$ 限在一条复直线上。若再规定这条直线上的一个具体向量，就确定了一个常微分初值问题。

<a id="regular-sl-initial-value-problem"></a>

**引理 1.1（值和通量确定初值解）。** 对任意 $\lambda\in\mathbb C$、任意 $c\in[a,b]$ 与任意 $(u_0,z_0)\in\mathbb C^2$，存在唯一的 $C^2([a,b],\mathbb C)$ 函数满足 $\mathcal L u=\lambda w u$、$u(c)=u_0$、$(pu')(c)=z_0$。

**证明。** 令 $z=pu'$，则等价的一阶系统为

$$
\frac{d}{dx}\binom{u}{z}=
\begin{pmatrix}0&p^{-1}\\q-\lambda w&0\end{pmatrix}\binom{u}{z}.
$$

记矩阵为 $M(x)$，初值向量为 $v_0$，并取 $K=\sup_{[a,b]}\|M(x)\|$，其中矩阵范数是欧氏算子范数。令 $v^{[0]}$ 为恒值 $v_0$，依次定义 $v^{[j+1]}(x)=\int_c^x M(s)v^{[j]}(s)\,ds$。在 $c$ 两侧分别取积分的绝对值，在归纳中得到 $\|v^{[j]}(x)\|\le\|v_0\|K^j|x-c|^j/j!$。因此级数一致收敛，其和 $v$ 满足 $v(x)=v_0+\int_c^x M(s)v(s)\,ds$，从而是 $C^1$ 的初值解。若两解之差为 $d$，则 $d$ 满足同一积分方程的零初值形式。重复代入 $j$ 次给出 $\|d(x)\|\le\sup_{[a,b]}\|d\|K^j|x-c|^j/j!$，令 $j\to\infty$ 得唯一性。系统中的 $u'=z/p$ 为 $C^1$ 函数，故第一坐标 $u$ 的确属于 $C^2$。$\square$

## 1.2 边界项消掉后留下哪些谱性质

对两个函数 $u,v$ 比较 $Au$ 与 $Av$ 的内积。积分中含 $q$ 的两项相消，含 $p$ 的两项合并成全导数，所以差值完全由端点决定。

<a id="regular-sl-green-identity"></a>

**命题 1.2（Green 恒等式）。** 对任意 $u,v\in C^2([a,b],\mathbb C)$，有

$$
\langle Au,v\rangle_w-\langle u,Av\rangle_w
=\bigl[u\overline{pv'}-(pu')\overline v\bigr]_a^b. \tag{1.2}
$$

若两者满足同一组分离条件 (1.1)，则右端为零。

**证明。** 展开左端并约去权 $w$，得到 $\int_a^b(u\overline{(pv')'}-(pu')'\overline v)\,dx$。将 $u\overline{pv'}-(pu')\overline v$ 求导，含 $u'\overline{v'}$ 的两项相消，余项就是被积函数。若满足 (1.1)，则在每个端点，$(u,pu')$ 和 $(\overline v,\overline{pv'})$ 皆在同一条一维核上，后者仍满足条件是因为边界系数实。它们组成的行列式为零，故每一个边界项分别消去。$\square$

<a id="regular-sl-real-orthogonal-simple"></a>

**定理 1.3（实性、正交与一维特征空间）。** 在 (1.1) 的正规分离边值问题中，每个特征值为实数，不同特征值的特征函数在 $\langle\cdot,\cdot\rangle_w$ 下正交，每个特征空间的复维数为一。可为每个特征值选实特征函数；任一非零实特征函数的零点都简单，且在 $[a,b]$ 上只有有限个。

**证明。** 对特征解 $u$ 取 $v=u$，则 (1.2) 的左端是 $(\lambda-\overline\lambda)\langle u,u\rangle_w$。由于权严格为正且 $u\ne0$，故 $\lambda=\overline\lambda$。用不同实特征值 $\lambda,\eta$ 的特征解 $u,v$ 代入同一恒等式，得 $(\lambda-\eta)\langle u,v\rangle_w=0$。每个固定特征值下，把解送到 $a$ 的值和通量，由引理 1.1 是单射，其像落在 (1.1) 的一维直线上，所以特征空间维数至多一。存在非零特征解使维数恰为一。系数、端点条件和特征值都实，取实部与虚部仍满足方程和边界，总有一个非零。

若非零实特征函数在某一点与其一阶导数同时为零，引理 1.1 使它恒为零，矛盾，所以零点都简单。若有无限个零点，在紧区间内可取不同零点趋于某个极限点。连续性令极限点为零，沿这列点取差商又令导数为零，与简单性矛盾。端点处用单侧差商同样成立。$\square$

## 1.3 两端固定给出能量下界

从现在起特别留意 Dirichlet 的分离条件 $u(a)=u(b)=0$。定义 $p_{\min}=\min_{[a,b]}p$、$w_{\max}=\max_{[a,b]}w$ 与 $m=\min_{[a,b]}q/w$。对非零特征函数，分部积分得到

$$
\lambda=\frac{\int_a^b(p|u'|^2+q|u|^2)\,dx}{\int_a^b w|u|^2\,dx}
\ge m+\frac{2p_{\min}}{w_{\max}(b-a)^2}. \tag{1.3}
$$

最后一步用到 $q\ge mw$，以及从 $u(a)=0$ 积分出 $|u(x)|^2\le (x-a)\int_a^b|u'|^2\,dx$。对 $x$ 积分给 $\int w|u|^2\le w_{\max}(b-a)^2\int |u'|^2/2$。若改变端点条件，分部积分中的边界值也会改变，式 (1.3) 此处专用于两端固定。

**例 1.4。** 在 $[0,\pi]$ 取 $p=w=1$、$q=0$，由 (1.3) 知 $\lambda>0$。写 $\omega=\sqrt\lambda$，满足左端条件的解是 $u(x)=C\sin(\omega x)$，由引理 1.1 这是所有满足左端条件的解。为了使右端也为零，$\omega\pi$ 必须是 $\pi$ 的正整数倍。所以特征值为 $n^2$，其非零特征函数可取 $\sin(nx)$，在内部恰有 $n-1$ 个零。变系数时失去这个三角公式，仍可用过零次数来辨认第几个模态。

## 习题

<div data-mb-exercise="ch01-ex01">

**练习 1.1。** 在端点取 $(pu')(a)=h_a u(a)$、$(pu')(b)=h_b u(b)$，其中 $h_a,h_b\in\mathbb R$。直接核对 (1.2) 的边界项消失，并写出特征值乘带权范数平方的能量公式，明确两个端点项的符号。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2。** 在 $[0,\pi]$ 取 $p=w=1$、$q=0$，采用 $u(0)=0$、$u'(\pi)=0$。先用分部积分排除 $\lambda\le0$，再求所有特征值和对应的实特征函数。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3。** 在 $[0,1]$ 取 $p=1$、$q=2$、$w=4$ 和两端 Dirichlet 条件。求所有特征值，并为每个特征值选一个带权范数为一的实特征函数。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4。** 证明非零实特征函数在任一内部零点的两侧变号。若某个实特征函数在 $(a,b)$ 上严格为正，证明与它属于不同特征值的每个非零实特征函数都在内部取到正值和负值。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5。** 在 $[0,\pi]$ 取 $p=1$、$q=0$ 和两端 Dirichlet 条件，这次把 $w$ 改成 $-1$。求全部特征值，指出此时为什么 (1.3) 的能量下界论证不再适用。

</div>

[本章习题解答](SOLUTIONS.md#第一章)
