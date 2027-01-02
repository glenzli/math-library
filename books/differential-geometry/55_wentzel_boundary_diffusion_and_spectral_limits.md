# 第五十五章　Wentzel 边界扩散谱及其渐近极限

加权 Steklov 问题通过内部的调和延拓耦合边界数据。若进一步计入边界的切向扩散，则得到 Wentzel 特征值问题。本章结合内部调和能量和边界切向能量建立其变分理论，分析边界扩散系数趋于零和趋于无穷时的第一正特征值，并在积圆筒上给出显式谱与最低模式的转换条件。

## 55.1 调和能量与切向能量的闭型

沿用第五十四章的 $M,\Sigma,f,d\mu,d\sigma_f$、加权调和延拓 $U_z$ 及 Dirichlet–Neumann 型 $q$。令 $P=-L_f^\Sigma$ 为非负边界加权 Laplace 算子，$d(z,w)=\int_\Sigma\langle\nabla_\Sigma z,\nabla_\Sigma w\rangle\,d\sigma_f$。对边界扩散系数 $\beta>0$，定义
$$
 q_\beta(z,w)=q(z,w)+\beta d(z,w),\qquad z,w\in H^1(\Sigma).
 \tag{55.1}
$$
当 $\beta=0$ 时令 $q_0=q$，此时型的定义域为 $H^{1/2}(\Sigma)$，不再限定为 $H^1(\Sigma)$。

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

**证明。** 对固定 $\beta>0$，$q_\beta(z,z)+\|z\|_\Sigma^2$ 的平方根与 $H^1(\Sigma)$ 范数等价：下界由 $q\ge0$ 得到，上界由 $H^1\hookrightarrow H^{1/2}$ 的连续嵌入及 $q$ 在后者上的有界性得到。$H^1(\Sigma)$ 至 $L^2$ 的嵌入为紧嵌入，故第五十四章的 Riesz 表示构造与紧自伴谱定理适用于 $q_\beta$。其零空间仍为全局常数，由 $q(z,z)=0$ 的等号条件可知。该构造还给出 (55.3) 及与 (54.3) 同型的极小极大公式（子空间取自 $H^1$）。

具体地，$\min(1,\beta)(\|z\|_\Sigma^2+d(z,z))\le q_\beta(z,z)+\|z\|_\Sigma^2$，而 $q(z,z)\le C\|z\|_{H^{1/2}}^2\le C_1\|z\|_{H^1}^2$。因此该型稠密定义且闭，Riesz 解算子在边界 $L^2$ 上紧、自伴、非负并为单射。边界维数至少为一，故有无限离散特征值列。

特征函数先满足弱等式 $T_f z+\beta Pz=w_k(\beta)z$。由于 $T_fz\in H^{-1/2}$，闭边界上的椭圆正则性先给 $z\in H^{3/2}$。若已知 $z\in H^{j+1/2}$，$j\ge1$ 为整数，则 Dirichlet 正则性给 $U_z\in H^{j+1}(M)$，对一阶法向导数取迹给 $T_f z\in H^{j-1/2}(\Sigma)$；于是 $Pz\in H^{j-1/2}$，再由边界椭圆正则性得 $z\in H^{j+3/2}$。迭代与 Sobolev 嵌入给光滑性，故弱等式就是 (55.2)。反过来，光滑函数满足 (55.2) 且边界迹非零时，由两次 Green 公式得到型的特征等式。

第一步中，$Pz\in H^{-1/2}$ 来自弱特征方程，而不是预先假设经典法向导数存在。每个后续 Sobolev 阶由已得到的边界正则性及内部 Dirichlet 正则性依次推出。若边界不连通，闭边界正则性逐分支应用，不要求 $P$ 在全空间可逆。

## 55.2 第一正特征值的单调性与渐近行为

写
$$
 \lambda_*=\min_{\substack{z\in H^1(\Sigma),\ \|z\|_\Sigma=1\\(z,1)_\Sigma=0}}d(z,z).
$$
定义的最小值可用紧嵌入得到：归一的极小序列在 $H^1$ 有界，取弱收敛子列，其 $L^2$ 强极限仍归一且零均值，再用能量弱下半连续性。记 $\mathcal E_*$ 为零均值空间中边界算子 $P$ 对应 $\lambda_*$ 的特征子空间，包含零向量。对极小者在零均值超平面求变分得弱特征方程；测试常数时两边都为零，故方程在全 $H^1$ 成立。反过来，归一的 $\lambda_*$ 特征函数取得此最小值。用边界椭圆正则性可取光滑代表。$\mathcal E_*$ 有限维，否则可取无穷个正交归一元，它们的 $H^1$ 范数有同一上界，却不能在 $L^2$ 中有收敛子列。

该零均值特征空间非零：极小者存在且归一。若 $\lambda_*=0$，这里的 $\mathcal E_*$ 是分支常数空间在全局常数正交补内的部分，并不包括任意全局常数。

若 $\Sigma$ 连通，则 $\lambda_*>0$：否则极小者的梯度为零，因而为常数，与零均值及归一化条件矛盾。若边界具有多个连通分支，则可选非零的分支常数，使其全边界均值为零，故 $\lambda_*=0$。此时切向能量的核中存在非常值的边界数据，其调和能量不随 $\beta$ 改变。

对 $\beta\ge0$，由两份能量的变分下界及用归一首个 Steklov 特征函数 $e$ 试探，得
$$
 \sigma_1+\beta\lambda_*\le w_1(\beta)
             \le \sigma_1+\beta d(e,e).
 \tag{55.4}
$$
由此得 $w_1(\beta)\to\sigma_1$（$\beta\downarrow0$）。由于 $e$ 光滑，(55.3) 在 $\beta=0$ 时即使限定于 $H^1$，也取得相同的最小值。从 (55.3) 可知 $w_1$ 为 $\beta$ 的非减凹函数：每个归一零均值的 $z$ 对应一个斜率非负的仿射函数；该函数在两系数凸组合处的值，不小于两端各自下确界的对应凸组合，最后对 $z$ 取下确界。

为确定边界扩散系数趋于无穷时的常数项，定义
$$
 \mu_*=\min_{\substack{z\in\mathcal E_*\\\|z\|_\Sigma=1}} q(z,z).
$$
由于 $\mathcal E_*$ 有限维，其单位球面紧致，故最小值达到。从而有

由 (54.4)，单位零均值迹的 $q$ 能量至少为 $\sigma_1>0$，故 $\mu_*\ge\sigma_1$。特别地，当边界不连通导致 $\lambda_*=0$ 时，强扩散极限仍为严格正的有限值。
$$
 \boxed{\displaystyle
 \lim_{\beta\to\infty}\bigl(w_1(\beta)-\beta\lambda_*\bigr)=\mu_* .}
 \tag{55.5}
$$
上界来自以 $\mu_*$ 的最小者试探。为证下界，取任意 $\beta_j\to\infty$，令 $z_j$ 为 (55.3) 的归一最小者。上界给 $0\le d(z_j,z_j)-\lambda_*\le\mu_*/\beta_j$，故 $z_j$ 在 $H^1$ 中有界。沿取下极限的子序列再抽子列，$z_j$ 在 $H^1$ 弱收敛，在 $H^{1/2}$ 强收敛到 $z$。极限仍归一且零均值，并由下半连续性满足 $d(z,z)\le\lambda_*$，所以 $z\in\mathcal E_*$。$q$ 的连续性给 $q(z_j,z_j)\to q(z,z)\ge\mu_*$。而 $w_1(\beta_j)-\beta_j\lambda_*\ge q(z_j,z_j)$，得所需下界。边界连通时，最低谱量随 $\beta$ 线性增大；边界不连通时，极限有限，来自内部对各分支常值的耦合。

上式的紧性步骤使用紧闭边界上的 $H^1\hookrightarrow H^{1/2}$ 紧嵌入；该强收敛足以控制一阶非局部边界型 $q$，仅有 $L^2$ 强收敛不能直接推出所用的 $q$ 收敛。由 (55.5) 可进一步得到渐近式 $w_1(\beta)=\beta\lambda_*+\mu_*+o(1)$。

## 55.3 积圆筒的显式谱与最低模式转换

考虑无权积圆筒 $[0,a]\times S_r^1$，其中 $a,r>0$，两个边界分支均为半径 $r$ 的圆。对于圆周常值模式，两分支上的相同常值对应零特征值；若边值互为相反数，则调和延拓为轴向线性函数，外法向通量为边值乘 $2/a$，边界扩散项为零。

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
当 $a=2r$ 时，较小的 $\beta$ 对应第一个非恒定圆周模式；$\beta$ 增至 $r(1-\tanh 1)$ 时，两类最低模式相遇，随后最低模式为两分支上的反号常值，谱隙不再随 $\beta$ 增加。边界切向能量控制分支内部的变化，而不能直接控制分支间的常数差。

在该正阈值处，圆周一次同号模式的二维空间和分支反号常值的一维空间同时达到第一正值，重数为三；阈值前后重数分别为二和一。

![积圆筒的 Wentzel 第一正特征值与模式转换](figures/55_wentzel_cylinder_mode_switch.svg)

取 $a=2r$，以 $\beta/r$ 为横轴、$r w_1(\beta)$ 为纵轴。由 (55.6)，精确曲线为 $\min\{1,\tanh 1+\beta/r\}$，两种候选模式在 $\beta/r=1-\tanh 1$ 处相遇。曲线上的折点对应最低谱簇重数由二经三变为一，之后增强切向扩散不能增加该分支间常值差模式的特征值。橙色和蓝色虚线分别表示两个候选模式，实线为有序第一正值。

## 习题

<div data-mb-exercise="ch55-ex01">

**练习 55.1。** 求无权 Euclidean 球 $B_R\subset\mathbb R^n$ 的全部 Wentzel 特征值（用球谐次数表示）；写出前两个不同的正值，说明 $w_1(\beta)$ 在 (55.4) 的下界取等。

</div>

<div data-mb-exercise="ch55-ex02">

**练习 55.2。** 对某个 $\beta>0$，证明 (55.4) 的下界取等，当且仅当边界上存在归一零均值函数，同时使 $q(z,z)$ 与 $d(z,z)$ 达到各自的最小值。这个取等条件会不会依赖所选的正 $\beta$？

</div>

<div data-mb-exercise="ch55-ex03">

**练习 55.3。** 对一般 $a,r>0$ 的积圆筒，以 $x=a/(2r)$ 表示正的模式转换阈值 $\beta$ 的存在条件及数值。若正阈值存在，确定阈值两侧及阈值处首个正特征值的重数。

</div>

<div data-mb-exercise="ch55-ex04">

**练习 55.4。** 保持 $f$ 不变，将 $g$ 改为 $s^2g$（$s>0$）。用最小最大式求 $w_k$ 在扩散系数固定为 $\beta$ 时的缩放律，以及当扩散系数也改为 $s\beta$ 时的缩放律。

</div>

<div data-mb-exercise="ch55-ex05">

**练习 55.5。** 设 $\Sigma$ 恰有两个连通分支 $\Sigma_0,\Sigma_1$，加权面积分别为 $A_0,A_1$。令 $u$ 为边值在 $\Sigma_0$ 上为 $0$、在 $\Sigma_1$ 上为 $1$ 的调和延拓，记 $\mathcal C_f=E(u)$。用它们表示 $\lim_{\beta\to\infty} w_1(\beta)$，并核对无权积圆筒的结果。

</div>

[查看本章题解](SOLUTIONS.md#第五十五章)
