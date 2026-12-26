# 第二百零七章　边界 AF 核的尺度扩张与离散交叉积满角

上一章的度数一等距元将规范 AF 核送入迹为原来 $1/q$ 的真角，这个角同态虽然在维数群上可逆，却不是整个含幺 AF 核的自同构。为将它变成真正的自同构，本章将同一个 AF 核沿角同态反复嵌入，构造一个非含幺的 AF 归纳极限。这个扩张中旧层的单位成为递增的有限投影，并可以兼容地赋予几何增长的迹；层级移位使自同构按固定比例缩放此迹。最后证明原边界交叉积与该扩张对整数群的缩减交叉积中的一个满角同构，从而把含幺纯无限代数的结构与非含幺 AF 尺度代数联系起来。

## 207.1　角自同态的归纳极限扩张

沿用第 206 章的 AF 核 $\mathcal F$、等距元 $v$、真角自同态 $\theta(a)=vav^*$，以及 $p=\theta(1)=vv^*$。定义非含幺归纳极限
$$
D=\varinjlim(\mathcal F\xrightarrow{\theta}\mathcal F\xrightarrow{\theta}\cdots).
$$
记第 $n$ 层的嵌入为 $\iota_n$（$n\ge0$），它们是单射星同态，并满足
$$
\iota_n(a)=\iota_{n+1}(\theta(a)).
$$
其像递增，$D$ 为其并的范数闭包。令 $e_n=\iota_n(1)$。

**命题 207.1（扩张的有限角）。** $e_n$ 为严格递增投影并构成 $D$ 的收缩逼近单位，且
$$
e_n D e_n=\iota_n(\mathcal F).
\tag{207.1}
$$
特别地 $D$ 非含幺。

**证明。** 因 $\theta(1)=p<1$，单射性给 $e_n=\iota_{n+1}(p)<\iota_{n+1}(1)=e_{n+1}$。在任何固定阶段 $m$ 上，当 $n\ge m$ 时，$e_n$ 作为包含其像的较大阶段单位左右固定该元素；由范数稠密性及收缩性，$e_n$ 对全 $D$ 是逼近单位。

固定 $n$，任取较后阶段 $m\ge n$。有 $e_n=\iota_m(\theta^{m-n}(1))$；而由定理 206.2 的迭代，$\theta^{m-n}(\mathcal F)=\theta^{m-n}(1)\mathcal F\theta^{m-n}(1)$。故
$$
e_n\iota_m(\mathcal F)e_n=\iota_m(\theta^{m-n}(\mathcal F))=\iota_n(\mathcal F).
$$
由范数稠密性及 $\iota_n(\mathcal F)$ 范数闭性，得 (207.1)。若 $D$ 含单位，则 $e_n$ 应范数趋于该单位，而严格递增的投影序列中连续两项之差的范数为一，不是范数 Cauchy 序列，矛盾。证毕。

**命题 207.2（扩张仍为 AF 代数）。** $D$ 是非含幺 AF $C^*$ 代数。

**证明。** 第 202 章有限阶段记 $\mathcal F_k$，命题 206.5 给 $\theta(\mathcal F_k)\subseteq\mathcal F_{k+1}$。令 $D_n=\iota_n(\mathcal F_{2n})$。它们有限维，且
$$
D_n=\iota_{n+1}(\theta(\mathcal F_{2n}))
\subseteq\iota_{n+1}(\mathcal F_{2n+1})
\subseteq D_{n+1}.
$$
任意固定阶段内的 $\iota_j(\mathcal F_k)$，当 $n\ge j$ 且 $k+n-j\le2n$ 时，包含于 $\iota_n(\mathcal F_{2n})=D_n$。由于每个 $\mathcal F$ 已是其有限阶段并的闭包、$D$ 又是各 $\iota_j(\mathcal F)$ 并的闭包，所以这些 $D_n$ 的并在 $D$ 中范数稠密。因而 $D$ 为 AF。证毕。

## 207.2　正真的尺度自同构及半有限迹

**定理 207.3（角同态的自同构扩张）。** 公式
$$
\beta(\iota_n(a))=\iota_n(\theta(a))
\tag{207.2}
$$
定义 $D$ 上的星自同构，其逆满足 $\beta^{-1}(\iota_n(a))=\iota_{n+1}(a)$。特别地 $\beta(e_{n+1})=e_n$、$\beta(e_0)=\iota_0(p)<e_0$。

**证明。** 两个公式与各阶段的归纳关系相容，因为 $\theta$ 与自身迭代交换。例如 $\iota_n(\theta(a))=\iota_{n+1}(\theta^2(a))$，保证 $\beta$ 不依赖阶段选择。两者在各阶段上均由等距星嵌入给出，并且在代数递增并上互逆：
$$
\beta(\iota_{n+1}(a))=\iota_{n+1}(\theta(a))=\iota_n(a),
\quad
\beta^{-1}(\iota_n(\theta(a)))=\iota_{n+1}(\theta(a))=\iota_n(a).
$$
故按范数连续延拓为 $D$ 的互逆星自同构。代入阶段单位 $a=1$ 即得投影公式。证毕。

为了刻画尺度，先在每个有限角 $\iota_n(\mathcal F)$ 上规定有限正迹
$$
t_n(\iota_n(a))=q^n\tau_\mathcal F(a).
$$
由定理 206.2，$t_{n+1}(\iota_{n+1}(\theta(a)))=q^{n+1}q^{-1}\tau_\mathcal F(a)=t_n(\iota_n(a))$，因此这些迹相容。

**定理 207.4（扩张 AF 代数的迹缩放）。** 在正元 $x\in D_+$ 上，定义
$$
\operatorname{Tr}_D(x)=\sup_n t_n(e_n x e_n)\in[0,\infty].
\tag{207.3}
$$
这是忠实下半连续半有限迹，其在 $\iota_n(\mathcal F)$ 正元上等于 $t_n$，并且
$$
\operatorname{Tr}_D(\beta(x))=q^{-1}\operatorname{Tr}_D(x)\quad(x\in D_+).
\tag{207.4}
$$

**证明。** 由 (207.1)，各角压缩确实在对应的 $\iota_n(\mathcal F)$ 内。若 $m\ge n$，用有限迹 $t_m$ 的迹性和相容性，
$$
t_n(e_nxe_n)=t_m(e_n x e_n)
=t_m((e_m x e_m)^{1/2} e_n(e_m x e_m)^{1/2})
\le t_m(e_mxe_m).
$$
故这些非负量关于 $n$ 单调。于是逐项正线性与单调极限给 $\operatorname{Tr}_D$ 的正齐次性和加法性（允许无穷）。作为连续正泛函值的上确界，它下半连续。若 $x=\iota_j(a)\ge0$，对所有 $n\ge j$ 有压缩等于自身且迹值 $t_j(x)$，故在该角限制一致。若 $\operatorname{Tr}_D(x)=0$，各 $t_n$ 忠实使 $e_nxe_n=0$，由逼近单位 $e_n$ 得 $x=0$，故忠实。全体正元可由正角压缩 $e_nxe_n$ 范数逼近，且这些压缩迹有限，给稠密定义的下半连续迹的半有限性（有限值正元范数稠密）。

为核对迹条件，任取 $a\in D$。由逼近单位性质，
$$
t_n(e_n a^*a e_n)=\lim_m t_n(e_n a^*e_m a e_n).
$$
对 $m,n$，在共同有限角中用迹性与相容性，
$$
t_n(e_n a^*e_m a e_n)=t_m(e_m a e_n a^* e_m).
$$
故
$$
\begin{aligned}
\operatorname{Tr}_D(a^*a)
&=\sup_n\sup_m t_n(e_n a^*e_m a e_n)\\
&=\sup_m\sup_n t_m(e_m a e_n a^*e_m)
=\operatorname{Tr}_D(aa^*).
\end{aligned}
$$
这里极限等于上确界，因为 $e_n$ 递增且角迹正。这样得到对全 $D$ 的迹条件。 进一步，对非零正元 $x$，取足够大 $n$ 使 $x^{1/2}e_nx^{1/2}\ne0$；该正元不超过 $x$，且由刚证的迹条件，其迹等于 $t_n(e_nxe_n)<\infty$。所以有限迹正元的半有限性还成立于这一由下方支配的意义。

最后由定理 207.3，$\beta$ 在第 $n$ 层将迹缩放为 $q^{-1}$（定义中 $q^n$ 系数不变而 $\theta$ 缩放 $\tau_\mathcal F$）。因此对任意 $x\in D_+$，
$$
\begin{aligned}
t_n(e_n\beta(x)e_n)
&=t_n(\beta(e_{n+1}xe_{n+1}))\\
&=q^{-1}t_{n+1}(e_{n+1}xe_{n+1}).
\end{aligned}
$$
对 $n$ 取上确界，递增上确界不受删去第零项影响，故得到 (207.4)。证毕。

特别地 $\operatorname{Tr}_D(e_n)=q^n$，趋于无穷；这是把原来归一化迹的真角缩放变成整体非含幺代数的无界迹缩放。非零有限迹角在此提供尺度参照。

## 207.3　离散交叉积与原边界代数的角

考虑 $L=D\rtimes_{\beta,r}\mathbb Z$，由正规协变表示的有限和 $\sum_{k\in\mathbb Z}a_k U^k$（$a_k\in D$）的范数闭包定义，其中 $U$ 是乘子代数中的正向群酉元，满足 $U a U^*=\beta(a)$。这仍是第 195 章的正规表示构造，只是系数代数改为非含幺、群改为 $\mathbb Z$；$D$ 忠实地嵌入 $L$，而 $U$ 左右乘有限和保持其中，因此为乘子。将 $e=e_0$ 视为其中投影，定义
$$
w=e U e=Ue .
$$
最后一个等式由 $UeU^*=\beta(e)\le e$ 得到。

**命题 207.5（角内的等距元及生成性）。** 在含幺角 $eLe$ 中，$w^*w=e$、$ww^*=\iota_0(p)$，且
$$
w\iota_0(a)w^*=\iota_0(\theta(a)),\qquad
w^*\iota_0(a)w=\iota_0(v^*av).
\tag{207.5}
$$
并且 $eLe=C^*(\iota_0(\mathcal F),w)$。

**证明。** 由 $w=Ue$，两个投影为 $e$ 与 $\beta(e)=\iota_0(p)$。对 $a\in\mathcal F$，$w\iota_0(a)w^*=U\iota_0(a)U^*=\iota_0(\theta(a))$。反向
$$
w^*\iota_0(a)w
=w^*\iota_0(p a p) w
=\iota_0(v^* a v),
$$
因为 $p a p=\theta(v^*a v)$，使用已证的正向关系并左右乘 $w^*,w$ 即得。

对每个 $k\ge0$，$w^k=U^k e$（由 $\beta^j(e)\le e$ 归纳），且 $\beta^k(e)\le e$。故任意 $a\in D$，
$$
e a U^k e=e a\beta^k(e)\,w^k,
$$
其中系数 $e a\beta^k(e)\in eDe=\iota_0(\mathcal F)$。对 $k<0$，取伴随化为正幂情形，并用 $\beta$ 的协变关系将系数重新放到左边。由于有限 Fourier 和稠密于 $L$，其 $e$-角稠密于 $eLe$，这给包含于右侧；反向生成元均属角，故等式成立。证毕。

## 207.4　图代数与满角的具体同构

设 $S_\lambda$ 为原图路径部分等距元；对任一图边 $f$ 定义
$$
T_f=\iota_0(S_f v^*)w\in eLe.
$$
这里 $S_f v^*$ 规范度数零，因而为 AF 核元素。

**定理 207.6（边界图代数的尺度交叉积满角实现）。** 存在含幺星同构
$$
B\cong e(D\rtimes_{\beta,r}\mathbb Z)e ,
\tag{207.6}
$$
将顶点投影 $p_s$ 映到 $\iota_0(p_s)$、边部分等距元 $S_f$ 映到 $T_f$。其中 $e$ 为 $L$ 的满投影（所生成的闭双边理想为全 $L$）。

**证明。** 首先 $T_f^*T_h
=w^*\iota_0(v S_f^*S_h v^*) w
=\iota_0(S_f^*S_h)$，最后使用 (207.5)。又
$$
T_fT_f^*=\iota_0(S_f v^* p v S_f^*)
=\iota_0(S_f S_f^*)
$$
因 $ww^*=\iota_0(p)$ 且 $v^*pv=1$。所以顶点和边满足原图的 Cuntz–Krieger 关系，给星同态 $\Psi:B\cong C^*(E)\to eLe$，顶点投影非零，且由图的条件 (L) 与定理 33.3 知单射。

为证满射，在各自环上求和：
$$
\sum_{s\in\mathcal D}T_{(s,s)}
=\iota_0(vv^*)w=\iota_0(p)w=w.
$$
另外对长度 $n$ 的任何图路径 $\lambda$，有 $\Psi(S_\lambda)=\iota_0(S_\lambda v^{*n})w^n$。长度一已成立，归纳利用 $w^n\iota_0(a)=\iota_0(\theta^n(a))w^n$（由 (207.5) 及 $w^*w=e$）。若再接一条合法边 $f$，则
$$
(S_\lambda v^{*n})\,\theta^n(S_fv^*)
=S_\lambda v^{*n}v^nS_fv^*v^{*n}
=S_{\lambda f}v^{*(n+1)},
$$
证明递推。于是对于等长路径的矩阵单位，
$$
\Psi(S_\lambda S_\nu^*)
=\iota_0(S_\lambda v^{*n}) w^n w^{*n}\iota_0(v^n S_\nu^*)
=\iota_0(S_\lambda S_\nu^*)
$$
因 $w^n w^{*n}=\iota_0(v^n v^{*n})$。故像含有所有有限层 $\iota_0(\mathcal F_n)$，也含其闭包 $\iota_0(\mathcal F)$，且包含 $w$。命题 207.5 因此给满射，即 (207.6)。

最后令 $J$ 为 $e$ 在 $L$ 中生成的闭双边理想。闭理想在乘子代数左右乘下保持不变：对 $x\in J$ 与乘子 $m$，取 $L$ 的收缩逼近单位 $f_i$，则 $m f_i x\in J$ 且范数趋于 $mx$，同理右乘。因 $U$ 为乘子，$U^{-n}e U^n=\beta^{-n}(e)=e_n$ 均属 $J$。对每个 $a\in D$，$e_n a\in J$ 且趋于 $a$，所以 $D\subseteq J$。再用乘子保持，任意 $a U^k$ 属于 $J$；这些项的有限和范数稠密于 $L$，故 $J=L$。证得满性。证毕。

这个实现的尺度作用明确地把非含幺 AF 代数上的迹乘以 $q^{-1}$，而整体含幺图代数作为其交叉积满角恢复出来。它与第 174–175 章的一般周期模因子的角扩张结构相呼应，但本章处理的是可由显式图生成元和 AF 有限层直接构造的 $C^*$ 代数版本，无需把弱闭代数的类型分类当作构造输入。

## 习题

[查看本章题解](SOLUTIONS.md#第二百零七章)

<div data-mb-exercise="ch207-ex01">

**练习 207.1（阶段投影及迹）。** 对 $F_2$ 的扩张，计算 $e_0,e_1,e_2$ 的迹，求 $e_2-e_0$ 的迹，并核对 $\beta(e_2)=e_1$ 的尺度关系。

</div>

<div data-mb-exercise="ch207-ex02">

**练习 207.2（自同构的正逆相容）。** 对 $a\in\mathcal F$，用归纳关系直接计算 $\beta\beta^{-1}(\iota_n(a))$ 与 $\beta^{-1}\beta(\iota_n(a))$，说明为什么扩张中的移位可以可逆。

</div>

<div data-mb-exercise="ch207-ex03">

**练习 207.3（角中等距元的幂）。** 设 $e=e_0,w=Ue$。对正整数 $n$，计算 $w^{*n}w^n$ 与 $w^n w^{*n}$，并求后者的有限角归一迹值。

</div>

<div data-mb-exercise="ch207-ex04">

**练习 207.4（图自环及角生成）。** 用 $T_f=\iota_0(S_f v^*)w$，验证对 $F_2$ 的四个自环部分等距元 $T_{s,s}$ 之和恰为 $w$。再计算 $T_{s,s}^*T_{t,t}$（$s,t$ 任意字母）。

</div>

<div data-mb-exercise="ch207-ex05">

**练习 207.5（满角投影的理想传播）。** 设闭双边理想 $J\subset L$ 包含 $e_0$。证明它包含所有 $e_n$ 和所有 $\iota_n(\mathcal F)$，并从有限 Fourier 和推出 $J=L$。

</div>
