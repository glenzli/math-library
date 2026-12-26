# 习题解答

以下用 $\theta_{i_1\cdots i_k}$ 或 $\xi_{i_1\cdots i_k}$ 表示按所列次序相乘的生成元。

## 第一章　奇变量与光滑函数怎样同处一层

<div data-mb-solution="ssm-parity-products-answer" data-mb-for="ssm-parity-products">

**解答 1.1。** 把前两个指标交换一次，得 $\theta_2\theta_1\theta_3=-\theta_{123}$。$\theta_1,\theta_{23},\theta_{123}$ 的奇偶度依次为奇、偶、奇。$\theta_1^2=\theta_{23}^2=0$，而 $\theta_1\theta_{23}=\theta_{123}=\theta_{23}\theta_1$，第二个等号用了两次交换。因此 $n^2=2\theta_{123}$。再乘 $n$ 时，两个单项式都有重复指标，故 $n^3=0$。截断在三次的原因是 $n$ 由正次数项组成，而 $n^2$ 中的交叉项因偶分量与奇分量交换而相加。

</div>

<div data-mb-solution="ssm-nonhomogeneous-unit-answer" data-mb-for="ssm-nonhomogeneous-unit">

**解答 1.2。** 取 $n=\theta_1+\theta_{23}$。上一题给 $n^2=2\theta_{123}$、$n^3=0$，所以

$$
(2+n)^{-1}=\frac12\left(1-\frac n2+\frac{n^2}{4}\right)
=\frac12-\frac{\theta_1+\theta_{23}}4+\frac{\theta_{123}}4.
$$

乘上 $2+n=2(1+n/2)$，零次项为 $1$，一次和二次项分别抵消，三次项为 $n^3/8=0$。两个因子都是同一元素 $n$ 的多项式，所以次序交换后仍得 $1$。若 $n$ 有逆，对 $n\,n^{-1}=1$ 取增广将得到 $0=1$，故 $n$ 无逆。

</div>

<div data-mb-solution="ssm-second-order-taylor-answer" data-mb-for="ssm-second-order-taylor">

**解答 1.3。** $\theta_{12}$、$\theta_{34}$ 都是偶元，彼此交换，且各自平方为零。因此 $\nu^2=2\theta_{1234}$，再乘 $\nu$ 时出现重复指标，得 $\nu^3=0$。在零点对 $e^t$ 作代入，前三个系数是 $1,1,1/2$，故 $\exp(\nu)=1+\nu+\theta_{1234}$。对 $(1+t)^{-1}$，相应系数为 $1,-1,1$，故 $(1+\nu)^{-1}=1-\nu+2\theta_{1234}$。后者与 $1+\nu$ 的乘积为 $1$，因为 $\nu^2=2\theta_{1234}$ 正好抵消二次项。

</div>

<div data-mb-solution="ssm-stalk-unit-answer" data-mb-for="ssm-stalk-unit">

**解答 1.4。** 底系数是 $x$，所以最大的可逆开集为 $(-2,0)\cup(0,2)$。在其上

$$
(x+\theta_{12})(x^{-1}-x^{-2}\theta_{12})
=1-x^{-1}\theta_{12}+x^{-1}\theta_{12}-x^{-2}\theta_{12}^2=1.
$$

两因子是偶元，故互换次序仍为 $1$。在 $x=0$ 处取值为零，芽落在茎的极大理想中。在 $x=1$ 处取值为 $1$，而且逆式在 $1$ 的邻域上给出逆芽。

</div>

<div data-mb-solution="ssm-mixed-even-increments-answer" data-mb-for="ssm-mixed-even-increments">

**解答 1.5。** $n_1^2=n_2^2=0$，但 $n_1n_2=\theta_{1234}$。因此只有多重指标 $(0,0),(1,0),(0,1),(1,1)$ 会贡献，且 $e^{x+y}$ 在零点对这些指标的导数都为 $1$。因 $(1,1)!=1$，直接代入得到

$$
1+n_1+n_2+n_1n_2=1+\theta_{12}+\theta_{34}+\theta_{1234}.
$$

两因子分别代入得 $1+n_1$ 和 $1+n_2$，相乘也得到同一个混合项 $\theta_{1234}$，其系数为 $1$。

</div>

## 第二章　在 Grassmann 测试点上换超坐标

<div data-mb-solution="ssm-test-naturality-answer" data-mb-for="ssm-test-naturality">

**解答 2.1。** 在 $\Lambda_2$ 中令 $\nu=\vartheta_1\vartheta_2$。有 $\nu^2=0$，故 $e^{a+\nu}=e^a(1+\nu)$，$\nu\cos(a+\nu)=\nu\cos a$。先代入的结果为 $e^a+(e^a+\cos a)\nu$。另一方面，

$$
\gamma(\nu)=(\xi_1+\xi_{234})\xi_1=-\xi_{1234},
$$

负号来自将最右的 $\xi_1$ 连续向左移三次。作用 $\gamma$ 后得到 $e^a-(e^a+\cos a)\xi_{1234}$。直接对 $\gamma P=(a-\xi_{1234},\xi_1+\xi_{234},\xi_1)$ 代入时，偶位移和两个奇值的乘积均为 $-\xi_{1234}$。它平方为零，所以指数给 $e^a(1-\xi_{1234})$，余弦项给 $-\xi_{1234}\cos a$，二者之和与前式一致。

</div>

<div data-mb-solution="ssm-even-odd-evaluation-answer" data-mb-for="ssm-even-odd-evaluation">

**解答 2.2。** 代入并用 $\xi_{34}\xi_2=\xi_{234}$，得

$$
Y=a^2+2a\xi_{34}+\xi_{12},\qquad
\Psi=\xi_1+a\xi_2+\xi_{234}.
$$

记 $D=2a\xi_{34}+\xi_{12}$。$D^2=4a\xi_{1234}$，$D^3=0$，故 $e^Y=e^{a^2}(1+2a\xi_{34}+\xi_{12}+2a\xi_{1234})$。乘上 $\Psi$ 时，$\xi_{12}$ 和 $\xi_{1234}$ 的乘积项全因重复指标而为零。$\xi_{34}$ 乘 $\xi_1$ 或 $\xi_2$ 需交换两次，而乘 $\xi_{234}$ 为零。结果是

$$
e^Y\Psi=e^{a^2}\bigl(\xi_1+a\xi_2+2a\xi_{134}+(1+2a^2)\xi_{234}\bigr).
$$

</div>

<div data-mb-solution="ssm-nontrivial-inverse-answer" data-mb-for="ssm-nontrivial-inverse">

**解答 2.3。** 写 $d=\xi_{34}$、$\nu=\xi_{12}$。两者偶、平方为零，且 $\nu\xi_1=\nu\xi_2=0$，因此

$$
Y=1+d+\nu,\qquad
\rho_1=e(\xi_1+\xi_{134}),\qquad
\rho_2=e^{-1}(\xi_2-\xi_{234}).
$$

在 $\rho_1\rho_2$ 中，交叉项 $\xi_{134}\xi_2$ 与 $-\xi_1\xi_{234}$ 分别为 $+\xi_{1234}$ 与 $-\xi_{1234}$，含 $\xi_{134}\xi_{234}$ 的项消失，故积为 $\nu$。逆式给 $Y-\nu=1+d$。此外 $e^{-Y}=e^{-1}(1-d)(1-\nu)$，$e^Y=e(1+d)(1+\nu)$，因为两个偶位移交换且各自平方为零。于是

$$
e^{-Y}\rho_1=(1-d^2)(1-\nu)\xi_1=\xi_1,\qquad
e^Y\rho_2=(1-d^2)(1+\nu)\xi_2=\xi_2,
$$

返回全部输入坐标。

</div>

<div data-mb-solution="ssm-invisible-coordinate-shift-answer" data-mb-for="ssm-invisible-coordinate-shift">

**解答 2.4。** 两组坐标数据的底系数均为 $x$，底映射都是恒等。$\Lambda_0$ 的奇部分为零。在 $\Lambda_1$ 中，所有奇元是同一生成元 $\xi_1$ 的实倍数，所以任意两个奇值的积为零。这两类测试代数上，两个坐标表达式都给出输入的偶值 $u$。在 $\Lambda_2$ 取测试点 $(a,\xi_1,\xi_2)$，像的偶坐标分别为 $a$ 和 $a+\xi_{12}$。$\xi_{12}$ 是非零基元，故两个像点可区分。

</div>

<div data-mb-solution="ssm-finite-test-separation-answer" data-mb-for="ssm-finite-test-separation">

**解答 2.5。** 对截面 $\sum_I f_I\theta^I$，指定的 $\Lambda_q$ 测试点在每个偶坐标上无幂零位移，赋值为 $\sum_I f_I(a)\xi^I$。取基元 $\xi^I$ 的系数便得 $f_I(a)$。对每个 $a\in U$ 作此计算，就恢复了整个函数 $f_I$。再取截面 $\theta_1\cdots\theta_q$，它在非空的 $U$ 上有常数顶项系数 $1$，所以非零。在 $\Lambda_m$ 测试点上，其像为 $q$ 个奇值之积。每个奇值属于 $J_m$，故这个积落在 $J_m^q$。当 $m<q$ 时 $J_m^q\subseteq J_m^{m+1}=0$，所求所有赋值均为零。

</div>
