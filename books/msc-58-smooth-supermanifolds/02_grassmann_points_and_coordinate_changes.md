# 第二章　在 Grassmann 测试点上换超坐标

在实直线上，坐标式 $y=x+\theta_1\theta_2$ 底部只给出 $y=x$。要看到实际的位移，可以让两个奇坐标分别取 Grassmann 代数中的两个生成元，再算它们的乘积。这样得到的新偶坐标仍有实底点，也带着一个可以用光滑函数继续计算的幂零量。本章先把这种赋值写成对结构层的代入，再讨论一般的局部坐标数据为什么给出拉回。最后同时改变偶坐标和两个奇坐标，通过两次代入检验变换与逆式。

## 2.1　测试点与截面的值

取有限实 Grassmann 代数 $A=\Lambda_m$，增广记为 $\epsilon_m$。定义光滑超域 $U^{p|q}$ 的一个 **$A$-测试点**为

$$
P=(u,\eta),\qquad
u\in A_{\bar0}^p,\quad \eta\in A_{\bar1}^q,\quad
a=(\epsilon_m u_1,\ldots,\epsilon_m u_p)\in U.
$$

称 $a$ 为 $P$ 的底点。写 $u_i=a_i+n_i$，其中 $n_i\in J_m\cap A_{\bar0}$。对在 $a$ 定义的截面芽 $s=\sum_I f_I\theta^I$，定义

$$
\operatorname{ev}_P(s)=\sum_I T_{a,n}(f_I)\eta^I,
\qquad
\eta^I=\eta_{i_1}\cdots\eta_{i_k}
\quad(I=\{i_1<\cdots<i_k\}).
$$

这里 $T_{a,n}$ 是[定理 1.3](01_grassmann_algebras_and_smooth_superdomains.md)的有限 Taylor 代入，取 $B=A_{\bar0}$、$J=J_m\cap A_{\bar0}$。可用统一截断阶 $m$。公式的值只依赖芽，因而也可以对任一含有 $a$ 的开集上的截面计算这个值。

**命题 2.1（赋值与换测试代数）。** $\operatorname{ev}_P$ 是唯一将 $x_i$ 送到 $u_i$、将 $\theta_j$ 送到 $\eta_j$ 的保持奇偶的含幺实代数同态 $\mathcal O_{U^{p|q},a}\to A$。设 $\gamma:A\to A'$ 是有限实 Grassmann 代数之间保持奇偶的含幺实代数同态。逐项施加 $\gamma$ 得同一底点上的测试点 $\gamma P=(\gamma u,\gamma\eta)$，且

$$
\gamma\circ\operatorname{ev}_P=\operatorname{ev}_{\gamma P}.
$$

**证明。** 定理 1.3 给光滑系数的同态，而奇值 $\eta_j$ 按命题 1.1 满足 Grassmann 符号规则。系数同态的像在偶部分，因而可以和所有奇值交换，乘法规则于是与结构层中的乘法一致。若有另一个给同样坐标值的同态，它在光滑函数的芽上必须等于 $T_{a,n}$，而各奇坐标的像又决定所有奇单项式的像，故两个同态相同。

若 $A'=\Lambda_\ell$，$\gamma$ 把每个奇生成元送到奇元，增广随即把这些像送到零。又因 $\gamma$ 固定实数，遂有 $\epsilon_\ell\gamma=\epsilon_m$，所以新测试点具有同一个底点。复合 $\gamma\circ\operatorname{ev}_P$ 与 $\operatorname{ev}_{\gamma P}$ 的坐标值相同，由唯一性即得等式。$\square$

例如 $A=\Lambda_0$ 时，$u=a,\eta=0$，赋值只保留底系数 $f_\varnothing(a)$。取 $A=\Lambda_q$，并用 $\xi_1,\ldots,\xi_q$ 表示它的标准生成元。对每个 $a\in U$，在测试点 $(a,\xi_1,\ldots,\xi_q)$ 的赋值为 $\sum_I f_I(a)\xi^I$。比较基系数可恢复每个 $f_I(a)$。让 $a$ 遍历开集，便可由这些赋值恢复该开集上的整个截面。

## 2.2　给定坐标数据怎样得到拉回

源超域为 $U^{p|q}$，目标超域为 $V^{r|s}$。用 $x_i,\theta_j$ 表示源坐标，用 $y_i,\psi_j$ 表示目标坐标。设源上的偶截面 $F_1,\ldots,F_r$ 和奇截面 $\Psi_1,\ldots,\Psi_s$ 已给出。要求

$$
\phi(x)=((F_1)_0(x),\ldots,(F_r)_0(x))\in V
\qquad(x\in U).
$$

于是 $\phi:U\to V$ 是普通光滑映射。记 $N_i=F_i-\phi_i$，则 $N_i$ 是偶元且属于由奇坐标生成的理想 $\mathcal J$。对目标开集 $W\subseteq V$，我们要求拉回把其截面送到 $\phi^{-1}(W)$ 上的截面，与开集限制交换。它在每个点处还须把目标茎的极大理想送入源茎的极大理想。这对应于普通坐标中，函数若在像点取零值，拉回后便在源点取零值。

**定理 2.2（坐标拉回）。** 存在唯一满足上述条件且保持奇偶的含幺实代数层拉回 $F^*$，使 $F^*(y_i)=F_i$、$F^*(\psi_j)=\Psi_j$。对普通光滑的系数函数 $f\in C^\infty(W,\mathbb R)$，它由下式给出。

$$
F^*(f)=\sum_{|\alpha|\leq q}
\frac{(\partial^\alpha f)\circ\phi}{\alpha!}\,N^\alpha .
$$

它按奇坐标生成的理想取商后，就是普通光滑拉回 $f\mapsto f\circ\phi$。对任意 $A$-测试点 $P$，坐标数据给出的像为

$$
F_A(P)=\big((\operatorname{ev}_P F_i)_{i=1}^r,
                 (\operatorname{ev}_P\Psi_j)_{j=1}^s\big).
$$

其底点是 $\phi(a)$，且在目标茎上有 $\operatorname{ev}_P\circ F^*=\operatorname{ev}_{F_A(P)}$。这些测试点映射与换测试代数相容。

**证明。** 对每个 $W$，式中各系数在 $\phi^{-1}(W)$ 上光滑，且所有 $N_i$ 在偶部分中交换。对 $fg$ 按多元 Leibniz 公式展开，任意总次数大于 $q$ 的乘积项都属于 $\mathcal J^{q+1}=0$，较低次数的项逐项与 $F^*(f)F^*(g)$ 相同。故式子给出通常光滑系数的含幺实代数同态。因为 $\Psi_j$ 是奇元，可以同时按 $\psi^I\mapsto\Psi^I$ 代入，于是得到整层的拉回。导数的限制就是局部限制函数的导数，所以这些公式与限制相容。

取底系数后，所有正次数的 Taylor 项和非空奇单项式都消失，只留下 $(f_\varnothing)\circ\phi$。因此在点 $a$ 上，拉回的取值等于原截面在 $\phi(a)$ 处的取值。由命题 1.2，它在茎上有要求的局部性。又由命题 2.1，$\operatorname{ev}_P\circ F^*$ 给定了等式右侧测试点的坐标值，故它就是右侧的赋值同态。自然性由同一命题给出，因为对每个坐标值都可交换 $\gamma$ 和代入。

若另一个拉回也给这些坐标值，对每个测试点复合赋值后，由命题 2.1 仍得到同一个目标芽赋值。取上一节的 $A=\Lambda_q$ 测试点，逐点比较基系数，便知在 $\phi^{-1}(W)$ 上的拉回截面相同。这对每个 $W$ 成立，故拉回唯一。$\square$

例如在源 $\mathbb R^{1|2}$、目标 $(0,\infty)^{1|0}$ 的坐标中，可取 $y=e^x+\theta_1\theta_2$。底映射 $x\mapsto e^x$ 保证对数在整个像上有定义。由于 $(\theta_1\theta_2)^2=0$，对 $\log y$ 的拉回为 $x+e^{-x}\theta_1\theta_2$。底映射是否落在目标开集，决定了这里能够代入哪些光滑函数。

## 2.3　含偶位移的双向坐标变换

取两个底空间都是 $\mathbb R$ 的 $1|2$ 超域，给出正向坐标数据

$$
y=x+\theta_1\theta_2,\qquad
\psi_1=e^x\theta_1,\qquad \psi_2=e^{-x}\theta_2.
$$

这两项奇坐标的缩放互为倒数，因此 $\psi_1\psi_2$ 有望记录偶坐标的位移。候选逆式为

$$
x=y-\psi_1\psi_2,\qquad
\theta_1=e^{-y}\psi_1,\qquad \theta_2=e^y\psi_2.
$$

**命题 2.3（双向代入）。** 这两组坐标数据各自定义光滑超域的拉回，且两者互为逆。

**证明。** 两组数据的底映射都是 $\mathbb R$ 的恒等映射，所以定理 2.2 可用于两个方向。取任意 Grassmann 测试代数，令输入偶值为 $X=a+d$，其中 $a$ 为实底点，$d$ 为幂零偶元，输入奇值为 $\eta_1,\eta_2$。记 $\nu=\eta_1\eta_2$。奇元的反交换与平方为零给出 $\nu^2=0$，并有 $\nu\eta_1=\nu\eta_2=0$。

有限 Taylor 代入给 $e^X=e^a\sum_{j=0}^{m}d^j/j!$，而乘法性给 $e^Xe^{-X}=1$。又因 $d,\nu$ 都是偶元，当 $j\geq1$ 时有 $(d\pm\nu)^j=d^j\pm j d^{j-1}\nu$，$j=0$ 的项为常数 $1$。由此得到

$$
e^{X+\nu}=e^X(1+\nu),\qquad
e^{X-\nu}=e^X(1-\nu).
$$

展开时出现的 $d^m\nu$ 属于 $J_m^{m+1}$，故为零。

从正向得到 $Y=X+\nu$、$\rho_1=e^X\eta_1,\ \rho_2=e^{-X}\eta_2$。它们满足 $\rho_1\rho_2=\nu$，候选逆式首先给 $Y-\rho_1\rho_2=X$。对奇值有

$$
e^{-Y}\rho_1=(1-\nu)\eta_1=\eta_1,\qquad
e^Y\rho_2=(1+\nu)\eta_2=\eta_2.
$$

反过来，从任意 $(Y,\rho_1,\rho_2)$ 出发，令 $\mu=\rho_1\rho_2$。候选逆式给 $X=Y-\mu$、$\eta_1=e^{-Y}\rho_1,\ \eta_2=e^Y\rho_2$，且 $\eta_1\eta_2=\mu$。正向第一项返回 $Y$，第二项为 $(1-\mu)\rho_1=\rho_1$，第三项为 $(1+\mu)\rho_2=\rho_2$。两个方向都返回输入。用定理 2.2 的拉回与测试赋值相容性，再用 $\Lambda_q$ 测试点逐点比较截面系数，得两次拉回的复合各为恒等。$\square$

例如取两个生成元的测试代数，让 $X=0$、$\eta_j=\xi_j$。正向变换给 $Y=\xi_1\xi_2$ 与原来的两个奇值。同一个实底点承载了非零的偶位移。这里的测试用于验证明确给出的局部坐标数据。一般超流形的态射及函数点观点可继续读 Deligne 与 Morgan 的 *Notes on Supersymmetry (following Joseph Bernstein)*，§2 的命题 2.4 和随后关于 $S$-点的讨论。[命题 2.4](https://ncatlab.org/nlab/files/DeligneMorgan-NotesOnSusy.pdf#page=26) · [函数点讨论](https://ncatlab.org/nlab/files/DeligneMorgan-NotesOnSusy.pdf#page=28)

## 2.4　习题

<div data-mb-exercise="ssm-test-naturality">

**习题 2.1。** 以 $\vartheta_j$ 表示 $\Lambda_2$ 的生成元，以 $\xi_j$ 表示 $\Lambda_4$ 的生成元。令 $\gamma:\Lambda_2\to\Lambda_4$ 由 $\vartheta_1\mapsto\xi_1+\xi_2\xi_3\xi_4$、$\vartheta_2\mapsto\xi_1$ 给出。在 $\mathbb R^{1|2}$ 上取 $P=(a+\vartheta_1\vartheta_2,\vartheta_1,\vartheta_2)$。对截面 $e^x+\theta_1\theta_2\cos x$，分别计算先在 $P$ 代入再作用 $\gamma$，以及先换到 $\gamma P$ 再代入的值。

</div>

<div data-mb-exercise="ssm-even-odd-evaluation">

**习题 2.2。** 从 $\mathbb R^{1|2}$ 到 $\mathbb R^{1|1}$，取坐标数据 $y=x^2+\theta_1\theta_2$、$\psi=\theta_1+x\theta_2$。在 $\Lambda_4$ 中给 $x$ 赋值 $a+\xi_3\xi_4$，给 $\theta_1,\theta_2$ 赋值 $\xi_1,\xi_2$。先求 $y,\psi$ 的像，再算目标截面 $e^y\psi$ 在像点处的值。

</div>

<div data-mb-exercise="ssm-nontrivial-inverse">

**习题 2.3。** 在命题 2.3 的坐标变换中，取测试代数 $\Lambda_4$，令 $X=1+\xi_3\xi_4$、$\eta_1=\xi_1,\eta_2=\xi_2$。求正向像点的三个坐标，核对奇坐标乘积的四次项，并用给定逆式返回输入。

</div>

<div data-mb-exercise="ssm-invisible-coordinate-shift">

**习题 2.4。** 比较从 $\mathbb R^{1|2}$ 到 $\mathbb R^{1|0}$ 的两组坐标数据 $y=x$ 与 $y=x+\theta_1\theta_2$。求它们的底映射。证明它们在所有 $\Lambda_0$ 测试点和所有 $\Lambda_1$ 测试点上取同样的像，并给出一个能够区分它们的 $\Lambda_2$ 测试点。

</div>

<div data-mb-exercise="ssm-finite-test-separation">

**习题 2.5。** 设 $U$ 非空且 $q\ge1$。说明怎样由每个底点 $a$ 上的 $\Lambda_q$ 测试点 $(a,\xi_1,\ldots,\xi_q)$ 恢复任一截面的全部光滑系数。若只允许用 $m<q$ 的 $\Lambda_m$ 测试点，给出一个在所有这类测试点上取零值的非零截面，并证明它确实处处取零值。

</div>
