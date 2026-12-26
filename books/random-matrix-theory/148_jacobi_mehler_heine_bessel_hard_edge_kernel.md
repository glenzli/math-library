# 第一百四十八章　Jacobi 硬边缘的 Bessel 核：从多项式级数到正交和式

第 146 章给出固定参数 Jacobi 系综的首一多项式及精确范数。第 37 章已看到当端点权均匀时，最小根的自然尺度是矩阵点数的平方倒数。本章证明对任意固定的两个合法端权参数，仍可在这一尺度上导出一个局部 Bessel 核。我们从多项式的有限 Taylor 级数及其统一界出发，直接将正交投影的和式变成 Riemann 积分。这种证明也处理原端权在零点发散的情况。

## 148.1　Jacobi 多项式的微分方程和有限级数

固定 $\alpha,\beta>-1$，权为 $w(t)=t^\alpha(1-t)^\beta$。设第 146 章的 Rodrigues 多项式为 $R_j$，令
$$
Q_j(t)=R_j(t)/j!,\qquad H_j=\int_0^1 Q_j(t)^2w(t)dt.
$$
$Q_j$ 不是首一的，但在零点的值为 $\Gamma(j+\alpha+1)/(\Gamma(\alpha+1)\Gamma(j+1))$，由引理 146.1 的 Leibniz 展开中唯一不消失的常数项得到。定义升积 $(a)_k=a(a+1)\cdots(a+k-1)$（空积为一）。

**引理 148.1（有限超几何表示）。** 对每个 $j\ge0$，
$$
Q_j(t)=\frac{\Gamma(j+\alpha+1)}{\Gamma(\alpha+1)\Gamma(j+1)}
\sum_{k=0}^j\frac{(-j)_k(j+\alpha+\beta+1)_k}{(\alpha+1)_k k!}t^k.
\tag{148.1}
$$

**证明。** 定义作用在多项式上的二阶算子
$$
\mathcal L f=t(1-t)f''+[\alpha+1-(\alpha+\beta+2)t]f'
=w^{-1}\frac d{dt}\big[t(1-t)w f'\big].
$$
对多项式 $f,g$，分部积分给 $\int w g\mathcal Lf=-\int t(1-t)w f'g'=\int w f\mathcal Lg$。边界无贡献，因为端点权 $t(1-t)w$ 在两端分别按 $t^{\alpha+1},(1-t)^{\beta+1}$ 消失。算子保持每个次数上界，且作用于首项 $t^j$ 的最高阶系数为 $-j(j+\alpha+\beta+1)$。由于 $Q_j$ 与全部低次多项式正交，由对称性，$\mathcal L Q_j$ 也与它们正交；它是次数不超过 $j$ 的多项式，因此只是 $Q_j$ 的常数倍，常数由最高项读出。

将 $Q_j(t)=\sum_k c_k t^k$ 代入 $\mathcal LQ_j+j(j+\alpha+\beta+1)Q_j=0$，比较 $t^k$ 系数有
$$
(k+1)(k+\alpha+1)c_{k+1}=-(j-k)(j+k+\alpha+\beta+1)c_k.
$$
因为 $\alpha>-1$，每个分母均为正。由上面的端点系数 $c_0=Q_j(0)$ 迭代到 $k=j$，恰得到 (148.1)。证毕。

由 (146.2) 的首一范数及 $Q_j$ 的前系数，也得到
$$
H_0=B(\alpha+1,\beta+1),\qquad
H_j=\frac{\Gamma(j+\alpha+1)\Gamma(j+\beta+1)}{(2j+\alpha+\beta+1)\Gamma(j+1)\Gamma(j+\alpha+\beta+1)}\quad(j\ge1).
\tag{148.2}
$$
Stirling 比值公式给 $H_j\sim(2j)^{-1}$；对所有 $j\ge0$，还可取常数 $c,C>0$ 使 $c/(j+1)\le H_j\le C/(j+1)$（有限个初值可吸收到常数中）。

## 148.2　加权 Mehler–Heine 端点极限

定义一个在全复平面上整的函数
$$
G_\alpha(x)=\sum_{k=0}^\infty\frac{(-x/4)^k}{k!\Gamma(k+\alpha+1)}.
\tag{148.3}
$$
分母参数均为正。由 Bessel 函数的幂级数定义，对 $x>0$，$G_\alpha(x)=(\sqrt x/2)^{-\alpha}J_\alpha(\sqrt x)$，而在零点直接用级数定义 $G_\alpha(0)=1/\Gamma(\alpha+1)$。

**定理 148.2（端点级数极限及全频段统一界）。** 对固定的 $L>0$，
$$
j^{-\alpha}Q_j(x/(4j^2))\longrightarrow G_\alpha(x)
\tag{148.4}
$$
在 $0\le x\le L$ 上一致。且存在常数 $C_L$ 使所有 $n\ge1$、$0\le j\le n$、$0\le x\le L$ 满足
$$
|Q_j(x/(4n^2))|\le C_L(j+1)^\alpha.
\tag{148.5}
$$

**证明。** 对固定 $k$，
$$
\frac{(-j)_k(j+\alpha+\beta+1)_k}{j^{2k}}\to(-1)^k
$$
由逐因子比较立得；外侧 Gamma 比满足 $j^{-\alpha}\Gamma(j+\alpha+1)/\Gamma(j+1)\to1$。所以将 (148.1) 代入 $x/(4j^2)$，对任何固定项均收敛到 (148.3) 的项。

为了交换求和与极限，当 $k\le j\le n$ 时，有 $|(-j)_k|\le(j+1)^k$、$|(j+\alpha+\beta+1)_k|\le[C(j+1)]^k$（$C$ 只依赖两个固定权参数），因此在 $t=x/(4n^2)$ 时级数项的绝对值不超过
$$
\frac{(CL')^k}{(\alpha+1)_k k!},
$$
其中 $L'$ 为仅依赖 $L$ 的常数，使用了 $(j+1)/n\le2$。右侧对 $k$ 可求和（相邻项比为常数除以 $(k+1)(\alpha+1+k)$），并且前因子被 $C(j+1)^\alpha$ 统一控制，因 Gamma 比渐近及有限初值成立。于是得到 (148.5)，也可用此共同级数界对 $j=n$ 的情形取极限，得到 (148.4) 的一致收敛。证毕。

这种估计的重要性在于低次多项式 $j\ll n$ 也受控。单独证明最高次多项式 $Q_n$ 的端点极限还不能自动把整个 $n$ 项 Gram 核换成积分，特别是 $\alpha$ 负时需要处理低次项相对较大这一点。

## 148.3　硬边缘核的 Riemann 和证明

以 Lebesgue 测度为参考，原 Jacobi 系综的秩 $n$ 核为
$$
K_n(t,u)=\sqrt{w(t)w(u)}\sum_{j=0}^{n-1}\frac{Q_j(t)Q_j(u)}{H_j}.
$$
令左端尺度变元 $x=4n^2 t$，并定义变换后的核
$$
\mathcal K_n(x,y)=\frac1{4n^2}K_n(x/(4n^2),y/(4n^2)).
$$
对 $x,y>0$，将共同的奇异或消失因子 $(xy)^{\alpha/2}$ 提出，记 $\overline{\mathcal K}_n(x,y)=(xy)^{-\alpha/2}\mathcal K_n(x,y)$；右侧在端点上由剩余多项式和权的连续形式延拓。

**定理 148.3（左硬边缘 Bessel 核）。** 对任意固定 $L>0$，$\overline{\mathcal K}_n$ 在 $[0,L]^2$ 上一致收敛至
$$
\overline{\mathcal B}_\alpha(x,y)=\frac{2}{4^{\alpha+1}}
\int_0^1 v^{2\alpha+1}G_\alpha(v^2x)G_\alpha(v^2y)dv.
\tag{148.6}
$$
故在正坐标上实际核极限是通常的 Bessel 核
$$
\mathcal B_\alpha(x,y)=(xy)^{\alpha/2}\overline{\mathcal B}_\alpha(x,y)=\frac14\int_0^1 J_\alpha(\sqrt{u x})J_\alpha(\sqrt{u y})du.
\tag{148.7}
$$
特别，对 $0<x\le L$ 有统一的对角界 $\mathcal K_n(x,x)\le C_L x^\alpha$（$n$ 充分大），且 $\mathcal B_\alpha(x,x)\le C_L x^\alpha$。

**证明。** 取 $n$ 充分大使 $L/(4n^2)<1/2$，提出权因子，得
$$
\overline{\mathcal K}_n(x,y)=(4n^2)^{-\alpha-1}
\left[(1-x/(4n^2))(1-y/(4n^2))\right]^{\beta/2}
\sum_{j=0}^{n-1}\frac{Q_j(x/(4n^2))Q_j(y/(4n^2))}{H_j}.
$$
中间的权因子一致趋于一。固定 $0<\delta<1$，先考虑 $\delta n\le j<n$ 的求和。令 $v_j=j/n$，则 $x/(4n^2)=v_j^2x/(4j^2)$。由定理 148.2，$Q_j(x/(4n^2))/j^\alpha\to G_\alpha(v_j^2x)$，统一于此段所有 $j$ 和 $x\in[0,L]$（右侧仍依赖 $j/n$）。又由 (148.2)，$H_j^{-1}/(2j)\to1$，在这一段也一致。因此把该段求和乘 $(4n^2)^{-\alpha-1}$ 后成为
$$
\frac2{4^{\alpha+1}}\cdot\frac1n\sum_{\delta n\le j<n}v_j^{2\alpha+1}G_\alpha(v_j^2x)G_\alpha(v_j^2y)+o(1).
$$
其中误差因 $v_j\in[\delta,1]$ 而一致可控。这是连续被积函数在紧参数集上的 Riemann 和，统一趋于对应 $v\in[\delta,1]$ 的积分。

剩余低次项，由 (148.5) 与 (148.2) 的界，总贡献绝对值至多
$$
C_L n^{-2\alpha-2}\sum_{j<\delta n}(j+1)^{2\alpha+1}
\le C_L (\delta+1/n)^{2\alpha+2},
$$
因为 $2\alpha+1>-1$，可以用单调幂积分或逐段比较控制此和。故先取 $n\to\infty$ 再令 $\delta\downarrow0$，该贡献趋零；极限积分的低端也因 $G_\alpha$ 在紧集上有界而受同一阶控制。得 (148.6) 的一致收敛。代入 $G_\alpha$ 和 Bessel 函数的关系，再以 $u=v^2$ 换元，得到 (148.7) 的系数 $1/4$。最后直接用 (148.5) 在全求和范围及上述幂和估计，给加权核的有界性，从而得到原核的对角界。证毕。

对于 $\alpha<0$，原核在零点可能发散，所以直接说它在闭端点的一致收敛是不正确的。加权核形式提供了适合整个包含端点区间的控制，并且由于 $\alpha>-1$，$x^\alpha$ 对零端可积。下一章将使用这一点证明空区间及两端联合计数极限。

## 习题

[查看本章题解](SOLUTIONS.md#第一百四十八章)

<div data-mb-exercise="ch148-ex01">

**习题 148.1。** 用 (148.1) 计算 $j=1$ 的 $Q_1(t)$，与第 146.1 题的 Rodrigues 计算核对；并直接代入微分方程验证。

</div>

<div data-mb-exercise="ch148-ex02">

**习题 148.2。** 当 $\alpha=\beta=0$，由 (148.2) 求 $H_j$，验证 $G_0(x)=J_0(\sqrt x)$，计算 $\overline{\mathcal B}_0(0,0)$，并与有限核在 $x=y=0$ 的精确值比较。

</div>

<div data-mb-exercise="ch148-ex03">

**习题 148.3。** 在定理 148.3 的低次求和估计中，取 $\alpha=-3/4$，计算 $\delta$ 的误差幂阶。若误将对角界替换为一致常数，将失去关于零端的哪一项性质？

</div>

<div data-mb-exercise="ch148-ex04">

**习题 148.4。** 从 (148.6) 求 $\overline{\mathcal B}_\alpha(0,0)$，由此给出 $\mathcal B_\alpha(x,x)$ 在 $x\downarrow0$ 时的首项。

</div>

<div data-mb-exercise="ch148-ex05">

**习题 148.5。** 证明 $\mathcal B_\alpha$ 在正半轴上为半正定核，并求 $\int_0^s\mathcal B_\alpha(x,x)dx$ 在 $s\downarrow0$ 时的首项。说明该积分有限所需的参数条件。

</div>
