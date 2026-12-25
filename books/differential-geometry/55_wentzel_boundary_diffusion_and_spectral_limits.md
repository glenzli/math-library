# 第五十五章　热量也能沿边界传开时，通量谱会怎么变

一条细长圆筒的两个端面，可以各自保持均匀，却一冷一热。只在端面上测温度的梯度，当然看不出这个差别；让内部达到调和平衡，沿圆筒方向的通量却立刻把它读了出来。如果边界本身也能扩散热量，合适的特征值问题就得把这两种作用同时保留。一个可实际算出的问题是：把端面上的扩散不断加快，最难消除的温差仍会沿圆周起伏，还是会改成两端之间的整体温差？

## 55.1 同一个边界值的两份能量

沿用第五十四章的 $M,\Sigma,f,d\mu,d\sigma_f$，以及加权调和延拓 $U_z$ 和 Dirichlet 到 Neumann 型 $q$。令 $P=-L_f^\Sigma$，即边界加权 Laplace 算子的负号版本，$d(z,w)=\int_\Sigma\langle\nabla_\Sigma z,\nabla_\Sigma w\rangle\,d\sigma_f$。对边界扩散系数 $\beta>0$，令
$$
 q_\beta(z,w)=q(z,w)+\beta d(z,w),\qquad z,w\in H^1(\Sigma).
 \tag{55.1}
$$
当 $\beta=0$ 时用 $q_0=q$，型的定义域是更大的 $H^{1/2}(\Sigma)$，而不是 $H^1(\Sigma)$。

**命题。** 对每个 $\beta>0$，$q_\beta$ 在边界 $L^2(\Sigma,d\sigma_f)$ 上有一组光滑正交规范特征函数，按重数排列的特征值满足 $0=w_0(\beta)<w_1(\beta)\le w_2(\beta)\le\cdots$，且趋于无穷。光滑特征函数的内部延拓满足 Wentzel 边界条件
$$
 L_f U_z=0,\qquad
 \partial_\nu U_z-\beta L_f^\Sigma z=w_k(\beta) z .
 \tag{55.2}
$$
首个正值由
$$
 w_1(\beta)=\min_{\substack{z\in H^1(\Sigma),\ \|z\|_\Sigma=1\\
                                (z,1)_\Sigma=0}}
                         \bigl(q(z,z)+\beta d(z,z)\bigr)
 \tag{55.3}
$$
给出。定义 $w_k(0)=\sigma_k$。

**证明。** 对固定 $\beta>0$，$q_\beta(z,z)+\|z\|_\Sigma^2$ 的平方根和 $H^1(\Sigma)$ 范数等价：下界直接来自 $q\ge0$，上界由 $H^1\hookrightarrow H^{1/2}$ 和 $q$ 在后者上的有界性得到。$H^1(\Sigma)$ 到 $L^2$ 的嵌入紧，因此第五十四章的 Riesz 构造及紧自伴谱论原样应用到 $q_\beta$；零空间仍为全局常数，因为 $q(z,z)=0$ 已迫使如此。该构造也证明了 (55.3) 及与 (54.3) 同型的最小最大式（此时子空间取自 $H^1$）。

特征函数先满足弱等式 $T_f z+\beta Pz=w_k(\beta)z$。由于 $T_fz\in H^{-1/2}$，闭边界上的椭圆正则性先给 $z\in H^{3/2}$。若已知 $z\in H^{j+1/2}$，$j\ge1$ 为整数，则 Dirichlet 正则性给 $U_z\in H^{j+1}(M)$，对一阶法向导数取迹给 $T_f z\in H^{j-1/2}(\Sigma)$；于是 $Pz\in H^{j-1/2}$，再由边界椭圆正则性得 $z\in H^{j+3/2}$。迭代与 Sobolev 嵌入给光滑性，故弱等式就是 (55.2)。反过来，光滑函数满足 (55.2) 且边界迹非零时，由两次 Green 公式得到型的特征等式。

## 55.2 扩散从零加到很强时，哪个空间决定最低模式

写
$$
 \lambda_*=\min_{\substack{z\in H^1(\Sigma),\ \|z\|_\Sigma=1\\(z,1)_\Sigma=0}}d(z,z).
$$
定义的最小值可用紧嵌入得到：归一的极小序列在 $H^1$ 有界，取弱收敛子列，其 $L^2$ 强极限仍归一且零均值，再用能量弱下半连续性。记 $\mathcal E_*$ 为零均值空间中边界算子 $P$ 对应 $\lambda_*$ 的特征子空间，包含零向量。对极小者在零均值超平面求变分得弱特征方程；测试常数时两边都为零，故方程在全 $H^1$ 成立。反过来，归一的 $\lambda_*$ 特征函数取得此最小值。用边界椭圆正则性可取光滑代表。$\mathcal E_*$ 有限维，否则可取无穷个正交归一元，它们的 $H^1$ 范数有同一上界，却不能在 $L^2$ 中有收敛子列。

若 $\Sigma$ 连通，$\lambda_*>0$：取得零意味着梯度零、因而为常数，和零均值及归一条件矛盾。若有多个分支，用分支常数配成零均值而非全零，即知 $\lambda_*=0$。最低模式究竟剩不剩下与 $\beta$ 无关的通量，关键便在这种分支常数。

对 $\beta\ge0$，由两份能量的变分下界及用归一首个 Steklov 特征函数 $e$ 试探，得
$$
 \sigma_1+\beta\lambda_*\le w_1(\beta)
             \le \sigma_1+\beta d(e,e).
 \tag{55.4}
$$
这立即给 $w_1(\beta)\to\sigma_1$（$\beta\downarrow0$）。光滑 $e$ 也说明 (55.3) 在 $\beta=0$ 时即使只用 $H^1$，仍取得同一个值。从 (55.3) 可见 $w_1$ 是 $\beta$ 的非减凹函数：对每个归一零均值 $z$，候选值是斜率非负的仿射函数；在任意两系数的凸组合上，该候选值不小于两端各自的下确界的对应组合，最后对 $z$ 取下确界。

为了读出强扩散时的常数项，定义
$$
 \mu_*=\min_{\substack{z\in\mathcal E_*\\\|z\|_\Sigma=1}} q(z,z).
$$
单位球在有限维的 $\mathcal E_*$ 中紧，故最小值达到。我们有
$$
 \boxed{\displaystyle
 \lim_{\beta\to\infty}\bigl(w_1(\beta)-\beta\lambda_*\bigr)=\mu_* .}
 \tag{55.5}
$$
上界来自以 $\mu_*$ 的最小者试探。为证下界，取任意 $\beta_j\to\infty$，令 $z_j$ 为 (55.3) 的归一最小者。上界给 $0\le d(z_j,z_j)-\lambda_*\le\mu_*/\beta_j$，故 $z_j$ 在 $H^1$ 中有界。沿取下极限的子序列再抽子列，$z_j$ 在 $H^1$ 弱收敛，在 $H^{1/2}$ 强收敛到 $z$。极限仍归一且零均值，并由下半连续性满足 $d(z,z)\le\lambda_*$，所以 $z\in\mathcal E_*$。$q$ 的连续性给 $q(z_j,z_j)\to q(z,z)\ge\mu_*$。而 $w_1(\beta_j)-\beta_j\lambda_*\ge q(z_j,z_j)$，得所需下界。边界连通时，最低谱量随 $\beta$ 线性增大；边界不连通时，极限有限，来自内部对各分支常值的耦合。

## 55.3 圆筒上的最低模式可以换位

取无权积圆筒 $[0,a]\times S_r^1$，其中 $a,r>0$，两个端面各为半径 $r$ 的圆。沿圆周取常数模式，两个端面同值给零特征值；端面取相反值时，内部是斜率常数的线性函数，外法向通量为边值乘 $2/a$，边界扩散项为零。

再取第 $m\ge1$ 个频率，$\omega=m/r$，设 $\phi$ 为圆周函数 $\cos(m\theta)$ 或 $\sin(m\theta)$。若两端边值同为 $\phi$，延拓为 $\cosh(\omega(t-a/2))\phi/\cosh(\omega a/2)$；若在 $0$ 端为 $-\phi$、在 $a$ 端为 $\phi$，延拓为 $\sinh(\omega(t-a/2))\phi/\sinh(\omega a/2)$。两个 $t$ 因子的二阶导数均为 $\omega^2$ 倍本身，抵消 $-\omega^2\phi$。在 $0$ 端取 $-\partial_t$，在 $a$ 端取 $+\partial_t$，分别得到两类 Wentzel 特征值
$$
 \omega\tanh(\omega a/2)+\beta\omega^2,\qquad
 \omega\coth(\omega a/2)+\beta\omega^2.
$$
对每个 $m$，第二个值较大，第一个值随 $m$ 严格递增，因为 $\omega$、$\tanh(\omega a/2)$ 都是正的递增函数。圆上的 Fourier 模式在 $L^2$ 中完备（第三十九章的球谐完备性在圆周上的情形），且每个频率的同号、反号端面数据张成该频率的双端面空间，因此完整谱给
$$
 w_1(\beta)=\min\left\{\frac2a,\;
      \frac1r\tanh\!\left(\frac a{2r}\right)+\frac\beta{r^2}\right\}.
 \tag{55.6}
$$
若 $a=2r$，小 $\beta$ 时最低模式在每条圆周上起伏；$\beta$ 增大到 $r(1-\tanh 1)$ 后，最低模式换成两端取反号常值，谱隙不再随 $\beta$ 增大。边界扩散越强，越会优先压制分支内部的变化，却不能直接抹掉分支之间的温差。

## 习题

<div data-mb-exercise="ch55-ex01">

**练习 55.1。** 求无权 Euclidean 球 $B_R\subset\mathbb R^n$ 的全部 Wentzel 特征值（用球谐次数表示）；写出前两个不同的正值，说明 $w_1(\beta)$ 在 (55.4) 的下界取等。

</div>

<div data-mb-exercise="ch55-ex02">

**练习 55.2。** 对某个 $\beta>0$，证明 (55.4) 的下界取等，当且仅当边界上存在归一零均值函数，同时使 $q(z,z)$ 与 $d(z,z)$ 达到各自的最小值。这个取等条件会不会依赖所选的正 $\beta$？

</div>

<div data-mb-exercise="ch55-ex03">

**练习 55.3。** 对一般 $a,r>0$ 的积圆筒，用 $x=a/(2r)$ 表示何时存在正的换位阈值 $\beta$，以及阈值的大小。对于正阈值，求阈值两侧和阈值处首个正特征值的重数。

</div>

<div data-mb-exercise="ch55-ex04">

**练习 55.4。** 保持 $f$ 不变，将 $g$ 改为 $s^2g$（$s>0$）。用最小最大式求 $w_k$ 在扩散系数固定为 $\beta$ 时的缩放律，以及当扩散系数也改为 $s\beta$ 时的缩放律。

</div>

<div data-mb-exercise="ch55-ex05">

**练习 55.5。** 设 $\Sigma$ 恰有两个连通分支 $\Sigma_0,\Sigma_1$，加权面积分别为 $A_0,A_1$。令 $u$ 为边值在 $\Sigma_0$ 上为 $0$、在 $\Sigma_1$ 上为 $1$ 的调和延拓，记 $\mathcal C_f=E(u)$。用它们表示 $\lim_{\beta\to\infty} w_1(\beta)$，并核对无权积圆筒的结果。

</div>

[查看本章题解](SOLUTIONS.md#第五十五章)
