# 第二十四章　从近端点的响应倒推整份能量，还缺哪个常数

如果两个能量只差一个加法常数，它们的近端点对每个输入都会完全相同。因此，看近端点的响应可以读出能量的形状，却不能读出它放在数轴上的起点。本章证明，这个常数正是凸 Hilbert 情形里仅有的缺口：在一个近端尺度上知道所有输入的强响应，再在一个点校准包络的高度，就能推回完整的 Mosco 收敛。关键是 Moreau 包络既能沿输入求导，也能沿近端尺度求导。

## 24.1 Moreau 包络的两种导数

沿用上一章的设定，简写 $J_\lambda=J_\lambda^F$、$u_\lambda(x)=(x-J_\lambda x)/\lambda$，后者是近端点的一个次梯度。

**命题 24.1（两向变化率）。** 固定 $\lambda>0$，$e_\lambda F$ 处处 Fréchet 可微，且
$$
        \nabla e_\lambda F(x)=u_\lambda(x),\qquad
        \|u_\lambda(x)-u_\lambda(x')\|\le \lambda^{-1}\|x-x'\|.
 \tag{24.1}
$$
固定 $x$，$e_\lambda F(x)$ 随 $\lambda>0$ 连续可微，并有
$$
        \frac{d}{d\lambda}e_\lambda F(x)=-\frac12\|u_\lambda(x)\|^2 .
 \tag{24.2}
$$
同时 $\|u_\lambda(x)\|$ 随 $\lambda$ 不增，并且 $e_\lambda F(x)\uparrow F(x)$ 当 $\lambda\downarrow0$（允许为 $+\infty$）。

**证明。** 设 $y=J_\lambda x$、$u=u_\lambda(x)$。用同一 $y$ 在输入 $x+h$ 的目标中测试，得到
$$
       e_\lambda F(x+h)-e_\lambda F(x)
                 \le \langle u,h\rangle+\frac{\|h\|^2}{2\lambda}.
$$
另一方面，用 $F(z)\ge F(y)+\langle u,z-y\rangle$ 在 $x+h$ 的目标中先对 $z$ 取下确界；仿射加平方项的最小值于 $z=x+h-\lambda u$ 取到，给下界 $\langle u,h\rangle$。二者夹住 Fréchet 导数，也同时给包络的支撑不等式。由 (23.3) 展开 $(I-J_\lambda)x-(I-J_\lambda)x'$ 的平方，得 $I-J_\lambda$ 非扩张，故 (24.1)。

若 $0<a<b$，次梯度单调性在 $J_a x=x-a u_a(x)$、$J_b x=x-b u_b(x)$ 给
$$
 (a+b)\langle u_a(x),u_b(x)\rangle
            \ge a\|u_a(x)\|^2+b\|u_b(x)\|^2.
$$
用 Cauchy–Schwarz，记 $A=\|u_a(x)\|, B=\|u_b(x)\|$，整理为 $(A-B)(aA-bB)\le0$；若 $A<B$，两因子都严格负，矛盾，故 $A\ge B$。近端点还满足
$$
       J_b x =J_a\bigl(x+(a-b)u_b(x)\bigr),
$$
因为右面输入与 $J_b x$ 的差是 $a u_b(x)$，符合近端次梯度条件。配合近端映射非扩张性和前述局部范数界，得 $J_\lambda x$ 对 $\lambda>0$ 连续。用 $J_\lambda x$ 在尺度 $\lambda+h$ 测试、用 $J_{\lambda+h}x$ 在尺度 $\lambda$ 测试，夹住两个包络之差。除以 $h$ 并使用 $J_{\lambda+h}x\to J_\lambda x$，得 (24.2)，其右端也连续。

当 $\lambda\downarrow0$，包络显然单调不减，且不超过 $F(x)$。若其极限有限，取 $F$ 的一个仿射下界 $F(z)\ge b+\langle c,z\rangle$，令 $r_\lambda=\|J_\lambda x-x\|$。包络至少为 $b+\langle c,x\rangle-\|c\|r_\lambda+r_\lambda^2/(2\lambda)$，故包络有上界迫使 $r_\lambda\to0$。由下半连续性，$\liminf_{\lambda\downarrow0}e_\lambda F(x)\ge\liminf F(J_\lambda x)\ge F(x)$，从而得相等；若包络无界，返回同一断言的无穷值情形。$\square$

## 24.2 一个尺度的近端响应足以还原其他尺度

**引理 24.2（近端参数转换）。** 对真下半连续凸函数 $F_n,F$，若有固定 $\lambda_0>0$，使 $J_{\lambda_0}^{F_n}x\to J_{\lambda_0}^Fx$ 对每个 $x$ 强成立，则对每个 $\lambda>0$ 也成立。

**证明。** 若 $\lambda>\lambda_0/2$，令 $y=J_\lambda^F x$、$y_n=J_\lambda^{F_n}x$。由次梯度条件，这两个点各自满足
$$
        y=J_{\lambda_0}^{F}\!\left(\frac{\lambda_0}{\lambda}x+
                                  \left(1-\frac{\lambda_0}{\lambda}\right)y\right),
$$
对 $y_n$ 使用 $F_n$ 同样成立。两个右边作为 $y$ 的函数，Lipschitz 常数最多 $\theta=|1-\lambda_0/\lambda|<1$。于是 $(1-\theta)\|y_n-y\|$ 不超过在固定点输入 $\frac{\lambda_0}{\lambda}x+(1-\frac{\lambda_0}{\lambda})y$ 处两套 $J_{\lambda_0}$ 的差，后者趋零。再把已经验证的尺度 $(3/4)\lambda_0$ 当作新起点，重复，得到所有正尺度。$\square$

## 24.3 逆定理：只需在一个点校准高度

**定理 24.3（Attouch 逆定理的 Hilbert 形式）。** 给定 $F_n,F$ 为真下半连续凸函数。以下条件等价：
1. $F_n$ Mosco 收敛到 $F$。
2. 存在一组 $\lambda_0>0,x_0\in H$，使 $J_{\lambda_0}^{F_n}x\to J_{\lambda_0}^Fx$ 对全部 $x\in H$ 强成立，并有 $e_{\lambda_0}F_n(x_0)\to e_{\lambda_0}F(x_0)$。

**证明。** 第一条推出第二条是上一章。不过若只知道近端点的收敛，仍看不出原函数加了怎样的常数，所以第二条还特意放入一项包络的归一化。

设第二条成立。由 (24.1)，在固定 $\lambda_0$ 时，包络梯度处处强收敛，且有与 $n$ 无关的 Lipschitz 常数。沿 $x_0$ 到任意 $x$ 的线段积分，两端的梯度由它们在 $x_0$ 的有界性及统一 Lipschitz 界控制，故由支配收敛和归一化，使 $e_{\lambda_0}F_n(x)\to e_{\lambda_0}F(x)$。已由引理 24.2 知道每个尺度的近端点也强收敛。在任意的正尺度闭区间 $[a,b]$ 内，(24.2) 的右端绝对值至多 $\|u_{a,n}(x)\|^2/2$；这里 $u_{a,n}(x)=(x-J_a^{F_n}x)/a$ 强收敛，因此统一有界。故沿尺度参数积分也可用支配收敛，将已知尺度的包络值收敛传到每个尺度。

现在若 $x_n\rightharpoonup x$，对固定 $\lambda>0$ 用 (24.1) 中的包络支撑不等式，得
$$
 F_n(x_n)\ge e_\lambda F_n(x_n)
       \ge e_\lambda F_n(x)+\langle u_{\lambda,n}(x),x_n-x\rangle.
$$
右端的第一项趋于 $e_\lambda F(x)$；对内积，强收敛的第一因子配合有界弱收敛的第二因子给零极限。令 $\lambda\downarrow0$，得到 $F(x)\le \liminf_n F_n(x_n)$。

最后为 $F(x)<\infty$ 构造恢复序列。取 $\lambda_k\downarrow0$，令 $y_k=J_{\lambda_k}^{F}x$。由命题 24.1 的证明，$y_k\to x$；因为 $F(y_k)\le e_{\lambda_k}F(x)\le F(x)$，由下半连续知 $F(y_k)\to F(x)$。对固定 $k$，近端点 $y_{k,n}=J_{\lambda_k}^{F_n}x$ 趋于 $y_k$，且由收敛的包络值减去收敛的平方项，$F_n(y_{k,n})\to F(y_k)$。令 $k$ 随 $n$ 足够缓慢增大，譬如选择递增阈值 $N_k$，使 $n\ge N_k$ 时函数值和点各相差不超过 $1/k$，再在 $N_k\le n<N_{k+1}$ 取 $y_{k,n}$。所得序列强趋于 $x$，且其能量趋于 $F(x)$。$F(x)=+\infty$ 时恢复要求自动成立。这样得到 Mosco 收敛。$\square$

因此“近端点会收敛”和“能量会收敛”不是无条件同义；一个高度基准是把形状和数值联系起来的必要信息。对闭凸集的指标函数，包络恰是平方距离除以 $2\lambda$，由投影即可确定高度，因而投影强收敛本身就足以恢复集合的 Mosco 收敛。可参看 [Attouch 的变分收敛专著](https://books.google.com/books/about/Variational_convergence_for_functions_an.html?id=oxGoAAAAIAAJ)。

## 习题

<div data-mb-exercise="ch24-ex01">

**24.1** 对 $F(x)=\alpha\|x\|^2/2$、$\alpha>0$，求 $J_\lambda^Fx$ 和 $e_\lambda F(x)$，直接核对 (24.1) 与 (24.2)。

</div>

<div data-mb-exercise="ch24-ex02">

**24.2** 对任意真下半连续凸 $F$，令 $F_n=F+(-1)^n$。证明所有近端映射完全不变，但 $F_n$ 不能 Mosco 收敛到任何真下半连续凸函数。可用定理 24.3 的必要方向。

</div>

<div data-mb-exercise="ch24-ex03">

**24.3** 让 $F_n=\iota_{C_n},F=\iota_C$，其中 $C_n,C$ 为非空闭凸集，假设对所有 $x$ 有 $P_{C_n}x\to P_C x$ 强。用本章定理证明指标函数 Mosco 收敛，并将两个 Mosco 条件分别翻译成集合上直接可以检验的条件。

</div>

<div data-mb-exercise="ch24-ex04">

**24.4** 若 $F_n$ Mosco 收敛到 $F$、$\lambda>0$ 固定，证明 $e_\lambda F_n$ 在任一范数紧集上关于 $x$ 一致收敛；同样证明近端映射也在这样的紧集上一致。关键是先给共同的局部 Lipschitz 界，再用有限覆盖。

</div>

<div data-mb-exercise="ch24-ex05">

**24.5** 若 $F_n$ Mosco 收敛到 $F$、$x_n\to x$ 强，且 $\lambda_n\to\lambda>0$，证明 $J_{\lambda_n}^{F_n}x_n\to J_\lambda^Fx$ 强。提示：对每个 $n$ 用两个尺度的近端恒等式，再用固定正尺度处的统一残差界。

</div>

[本章习题解答](SOLUTIONS.md#第二十四章)
