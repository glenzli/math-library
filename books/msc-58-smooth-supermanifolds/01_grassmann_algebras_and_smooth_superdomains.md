# 第一章　奇变量与光滑函数怎样同处一层

设有两个新变量 $\theta_1,\theta_2$，交换它们的乘积时要加一个负号，每个变量的平方又为零。它们的乘积 $\theta_1\theta_2$ 可以像一个偶变量那样与别的量交换，但它本身的平方也为零。现在往实坐标 $x$ 上加这个量，能否解释 $f(x+\theta_1\theta_2)$，其中 $f$ 只是光滑函数？要回答这个问题，先弄清奇变量的乘法，再用有限的导数数据给光滑函数赋值。

## 1.1　把反交换写进乘法

固定整数 $q\geq0$。实 **Grassmann 代数** $\Lambda_q$ 的向量空间有基 $\theta^I$，其中 $I\subseteq\{1,\ldots,q\}$。若 $I=\{i_1<\cdots<i_r\}$，记 $\theta^I=\theta_{i_1}\cdots\theta_{i_r}$，空集对应 $1$。乘法按下式双线性延拓。

$$
\theta^I\theta^J=
\begin{cases}
0,& I\cap J\ne\varnothing,\\
(-1)^{\nu(I,J)}\theta^{I\cup J},&I\cap J=\varnothing,
\end{cases}
\qquad
\nu(I,J)=\#\{(i,j)\in I\times J\mid i>j\}.
$$

也就是说，乘积中有重复指标时取零，否则将两串指标合并为递增次序，每交换一对奇生成元贡献一个负号。例如 $\theta_2\theta_1\theta_3=-\theta_1\theta_2\theta_3$。

**命题 1.1（分次交换与奇元代入）。** 上述乘法使 $\Lambda_q$ 成为结合含幺实代数，并以外次数的奇偶分解为 $\Lambda_{q,\bar 0}\oplus\Lambda_{q,\bar 1}$。对齐次奇偶元 $a,b$，有 $ab=(-1)^{|a||b|}ba$，其中 $|a|,|b|\in\{0,1\}$。在任意满足同样符号规则的实 $\mathbb Z/2$-分次含幺代数 $B$ 中，指定 $q$ 个奇元 $b_i$，便唯一确定一个保持奇偶的含幺实代数同态 $\Lambda_q\to B$，使 $\theta_i\mapsto b_i$。

**证明。** 对三个基单项式，若任意两个指标集相交，则两个结合次序都因重复指标而为零。若 $I,J,K$ 两两不交，两个次序的符号指数都是 $\nu(I,J)+\nu(I,K)+\nu(J,K)$，故乘法结合。空指标集给出单位。非零的基乘积次数是两个次数之和，所以奇偶分解与乘法相容。对不交的 $I,J$，$\nu(I,J)+\nu(J,I)=|I||J|$，其中集合的竖线记号表示基数。因此交换次序给出所需符号。对有交的情形，两边都为零，最后按双线性延拓到相同奇偶的元素。

在 $B$ 中，奇元 $b_i$ 的平方满足 $b_i^2=-b_i^2$。因为工作在实数上，所以 $b_i^2=0$。两个奇元反交换，故把 $\theta^I$ 映到依递增指标相乘的 $b_{i_1}\cdots b_{i_r}$，恰保持重复指标取零及交换符号的乘法规则。这给出所求同态。生成元的像已经决定每个基单项式的像，故唯一。$\square$

满足命题中的奇偶交换规则的代数称为**超交换代数**。偶元与所有元素交换，奇元的平方为零。若元素混有两个奇偶部分，平方可能非零。例如在 $\Lambda_3$ 中，$\theta_1$ 为奇，$\theta_2\theta_3$ 为偶，$n=\theta_1+\theta_2\theta_3$ 满足

$$
n^2=2\theta_1\theta_2\theta_3,\qquad n^3=0.
$$

## 1.2　从增广读出底部与单位

将元素 $\sum_I a_I\theta^I$ 送到常数系数 $a_{\varnothing}$，得到含幺代数同态 $\epsilon_q:\Lambda_q\to\mathbb R$，称为**增广**。记 $J_q=\ker\epsilon_q$，即正外次数的项生成的理想。乘 $q+1$ 个正次数单项式必有重复指标，所以 $J_q^{q+1}=0$。当 $q\ge1$ 时，$\theta_1\cdots\theta_q$ 显示 $J_q^q\ne0$。当 $q=0$ 时，$\Lambda_0=\mathbb R$ 且 $J_0=0$。正次数偶元从二次项开始，因此 $J_q\cap\Lambda_{q,\bar0}$ 中任意 $\lfloor q/2\rfloor+1$ 项的乘积为零。

任一 $a\in\Lambda_q$ 可写为 $a=a_0+n$，其中 $a_0\in\mathbb R,n\in J_q$。若 $a_0=0$，增广会把它送到零，故它无法可逆。若 $a_0\ne0$，则

$$
a^{-1}=a_0^{-1}\sum_{\ell=0}^q(-a_0^{-1}n)^\ell.
$$

把有限和乘以 $a$，相邻项依次抵消，余项因 $n^{q+1}=0$ 而消失。由于用了同一个元素的幂，左右各乘都成立。比如 $1+\theta_1\theta_2$ 的逆是 $1-\theta_1\theta_2$。

## 1.3　局部光滑超域的结构层

令 $p\geq0$，$U\subseteq\mathbb R^p$ 为开集。记 **光滑超域** $U^{p|q}$ 的底空间为 $U$，对每个开子集 $W\subseteq U$ 赋予截面代数

$$
\mathcal O_{U^{p|q}}(W)=C^\infty(W,\mathbb R)\otimes_{\mathbb R}\Lambda_q .
$$

每个截面可唯一写作 $\sum_I f_I(x)\theta^I$，$f_I\in C^\infty(W,\mathbb R)$。光滑系数均为偶元，乘法在 Grassmann 因子上按命题 1.1 计算。限制和粘合按有限多个 $f_I$ 分别进行，因而这是一个超交换代数层。对 $p=0$，非空的 $U$ 是一个点。对 $q=0$，得到通常的光滑函数层。

写 $s_0=f_{\varnothing}$ 为截面 $s$ 的**底系数**。取底系数给出从 $\mathcal O_{U^{p|q}}$ 到通常光滑函数层的满射。核 $\mathcal J$ 由奇坐标 $\theta_i$ 生成，且 $\mathcal J^{q+1}=0$。因此按奇坐标生成的理想作商，得到普通光滑底空间上的函数层。若 $x\in U$，茎 $\mathcal O_{U^{p|q},x}$ 上的取值为 $s\mapsto s_0(x)$。

**命题 1.2（单位与局部化）。** 截面 $s\in\mathcal O_{U^{p|q}}(W)$ 可逆，当且仅当底系数 $s_0$ 在 $W$ 上处处非零。对于 $x\in U$，截面的芽在 $x$ 处可逆，当且仅当 $s_0(x)\ne0$。茎的非单位构成取值映射到 $\mathbb R$ 的核。

**证明。** 若 $s$ 可逆，取底系数给 $s_0$ 的光滑逆，所以 $s_0$ 处处非零。若 $s_0$ 处处非零，先用普通光滑函数 $1/s_0$，再对 $s=s_0+n$ 以相同的有限几何和求逆，因为 $n^{q+1}=0$。在茎中，若 $s_0(x)\ne0$，连续性给一个 $x$ 的开邻域，$s_0$ 在其中非零，故相应芽可逆。若 $s_0(x)=0$，任何乘积的取值都不能是一，所以芽不是单位。因此非单位恰为取值映射的核。该映射满射到域 $\mathbb R$，故该理想极大。所有真理想都不含单位，故都包含在这个理想中。$\square$

例如在 $\mathbb R^{1|2}$ 上，截面 $x+\theta_1\theta_2$ 在 $x=0$ 处不可逆，而在 $x\ne0$ 的开集上可逆，逆为 $x^{-1}-x^{-2}\theta_1\theta_2$。光滑的分母要先在底空间上检查，幂零项则由有限和处理。

一个 $p|q$ 维**实光滑超流形**是带有超交换实代数层的 Hausdorff、第二可数空间，每个点有一个开邻域连同其层同构于某个 $U^{p|q}$。这里的同构同时给出底空间的同胚和与限制相容的截面代数同构。本单元使用一个这样的坐标邻域，先解决在其中怎样对光滑函数作代入。

## 1.4　将光滑函数代入幂零偶参数

设 $B$ 为含幺交换实代数，$J\subseteq B$ 为理想且 $J^{N+1}=0$，其中 $N\ge0$。给定 $a\in U$ 及 $n_1,\ldots,n_p\in J$，可以用一个代数同态来解释光滑函数的符号值 $f(a+n)$。在超交换代数上，以下构造用于偶部分，因为偶元可以彼此相乘而不产生符号。

**定理 1.3（有限 Taylor 代入）。** 存在唯一的含幺实代数同态 $T_{a,n}:C^\infty_{U,a}\to B$ 将坐标函数 $x_i$ 的芽送到 $a_i+n_i$。其值为

$$
T_{a,n}(f)=\sum_{|\alpha|\leq N}
\frac{(\partial^\alpha f)(a)}{\alpha!}\,n^\alpha .
$$

这里 $\alpha$ 是 $p$ 项非负整数多重指标，$\alpha!=\prod_i\alpha_i!$，$n^\alpha=\prod_i n_i^{\alpha_i}$。当 $p=0$ 时只有常数项。

**证明。** 右式只用芽在 $a$ 的导数，故与芽的局部代表无关。它保持实线性和单位，并给坐标所需的值。若 $N=0$，理想为零，公式就是在 $a$ 处取值。一般情形下，用多元乘积求导公式

$$
\frac{\partial^\alpha(fg)(a)}{\alpha!}
=\sum_{\beta+\gamma=\alpha}
\frac{\partial^\beta f(a)}{\beta!}\frac{\partial^\gamma g(a)}{\gamma!}
$$

对照两个代入值的乘积。总次数超过 $N$ 的乘积项含超过 $N$ 个来自 $J$ 的因子，均为零。保留的低次项恰组成 $(fg)$ 的代入值，故公式给出代数同态。

为证唯一性，在 $a$ 的小球邻域内对光滑函数用带积分余项的 Taylor 公式。余项可写成有限和 $\sum_{|\alpha|=N+1}(x-a)^\alpha h_\alpha(x)$，其中 $h_\alpha$ 光滑。例如令 $t=x-a$，沿线段 $a+st$（$0\le s\le1$）做一元 Taylor 展开，积分余项按多重指标分解为含 $t^\alpha$ 的这些项。系数由光滑函数在固定紧区间上的积分给出，因而光滑。任何将 $x_i-a_i$ 送到 $n_i$ 的代数同态都杀掉这些余项，因此只能取上式的值。$\square$

例如取 $\Lambda_2$ 的偶部分及 $\nu=\theta_1\theta_2$，有 $\nu^2=0$，所以 $\exp(a+\nu)=e^a+e^a\nu$。这个计算只需光滑函数在 $a$ 的一阶导数。若底点本身随坐标移动，同一个有限公式仍能给出光滑系数。[第二章](02_grassmann_points_and_coordinate_changes.md)用它定义超域的坐标代入。

## 1.5　习题

<div data-mb-exercise="ssm-parity-products">

**习题 1.1。** 在 $\Lambda_3$ 中计算 $\theta_2\theta_1\theta_3$，确定 $\theta_1$、$\theta_2\theta_3$ 和 $\theta_1\theta_2\theta_3$ 的奇偶度，再逐项计算 $n=\theta_1+\theta_2\theta_3$ 的平方与立方。

</div>

<div data-mb-exercise="ssm-nonhomogeneous-unit">

**习题 1.2。** 在 $\Lambda_3$ 中，求 $2+\theta_1+\theta_2\theta_3$ 的乘法逆，并说明为什么 $\theta_1+\theta_2\theta_3$ 本身不可逆。

</div>

<div data-mb-exercise="ssm-second-order-taylor">

**习题 1.3。** 在 $\Lambda_4$ 的偶部分中取 $\nu=\theta_1\theta_2+\theta_3\theta_4$。计算 $\nu^2,\nu^3$，并以有限 Taylor 代入求 $\exp(\nu)$ 和 $(1+\nu)^{-1}$。

</div>

<div data-mb-exercise="ssm-stalk-unit">

**习题 1.4。** 在 $(-2,2)^{1|2}$ 上取截面 $s=x+\theta_1\theta_2$。求它可逆的最大开子域和逆式，分别判断在 $x=0$ 与 $x=1$ 处的芽是否为单位。

</div>

<div data-mb-exercise="ssm-mixed-even-increments">

**习题 1.5。** 在 $\Lambda_4$ 的偶部分中取 $n_1=\theta_1\theta_2,n_2=\theta_3\theta_4$。在底点 $(0,0)$ 对 $f(x,y)=e^{x+y}$ 作有限 Taylor 代入。再分别代入 $e^x,e^y$ 后相乘，核对二式的混合项。

</div>
