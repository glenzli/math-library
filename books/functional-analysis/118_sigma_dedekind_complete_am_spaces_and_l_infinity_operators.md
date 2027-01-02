# 第一百一十八章 可数 Dedekind 完备的 AM 空间与 L∞ 算子

上一章将基本不连通的紧空间与 Grothendieck 序列性质联系起来。在测度论中，对于 $L^\infty$ 及其他具有序单位的 Banach 格，连续函数表示中的紧空间未必具有明确的拓扑描述。本章给出序论刻画：$C(K)$ 的可数 Dedekind 完备性等价于 $K$ 的基本不连通性。利用 AM 空间表示定理，可推出 $L^\infty$ 空间的 Grothendieck 性质，并区分其到可分目标空间的弱紧性与范数紧性。

## 118.1 可数 Dedekind 完备性的定义

若实向量格 $E$ 中每个非空、可数且有序上界的子集均有 $E$ 中的上确界，则称该向量格为可数 Dedekind 完备。等价地，每个有序上界的递增序列存在上确界：对一般序列取前 $n$ 项的格上确界，便得到递增序列。此处上确界指最小序上界，在连续函数空间中未必就是逐点上确界。复 Banach 格或 $C(K;\mathbb C)$ 的可数 Dedekind 完备性是指其实格部分的相应性质。

**定理。** $C(K;\mathbb R)$ 可数 Dedekind 完备，当且仅当 $K$ 基本不连通。

空紧空间的两项性质均平凡，以下设 $K$ 非空。先证明必要性。给定非负连续 $f$，令 $U=\{f>0\}$。函数 $f_n=\min(nf,1)$ 递增，且被常值函数一控制。设 $F=\sup_n f_n$ 在 $C(K)$ 中存在。因为 $0\le F\le1$，且在 $U$ 内 $f_n(x)\uparrow1$，所以 $F=1$ 在 $U$ 及其闭包上。若 $x\notin\overline U$，则在 $\overline U$ 外的开邻域可选择连续函数 $0\le\eta\le1$，$\eta(x)=1$，$\eta=0$ 在 $\overline U$ 上。函数 $(1-\eta)F$ 仍是所有 $f_n$ 的序上界：在 $\overline U$ 上没改变，在外面 $f_n=0$ 且该函数非负。由最小上界性 $F\le(1-\eta)F$，故 $F(x)=0$。因此 $F=\mathbf1_{\overline U}$，其连续性说明 $\overline U$ 开闭。对任意实连续函数的余零集，可先取绝对值转成这种情形，故 $K$ 基本不连通。

## 118.2 序上确界的水平集构造

反之，假设 $K$ 基本不连通，且 $(f_n)$ 是有序上界的递增实连续函数序列。存在实常数 $a,b$ 使 $a\le f_n(x)\le b$ 对所有 $n,x$ 成立：可分别取下界为 $f_1$ 的最小值，上界为给定连续上界的最大值。对每个有理数 $r$，令

$$
U_r=\bigcup_{n\ge1}\{x:f_n(x)>r\},\qquad C_r=\overline{U_r}.
$$

每个 $\{x:f_n(x)>r\}$ 是非负连续函数 $(f_n-r)_+$ 的余零集；由习题117.1，可数个余零集的并仍为余零集，故 $U_r$ 为余零集，$C_r$ 开闭。又当 $r<s$ 时，$C_s\subset C_r$。定义

$$
F(x)=\sup\{r\in\mathbb Q:x\in C_r\}.
$$

由 $a,b$ 所给的统一界，该集合非空且有上界，$a\le F\le b$。证明 $F$ 连续：对实数 $t$，

$$
\{F>t\}=\bigcup_{\substack{r\in\mathbb Q\\r>t}}C_r,\qquad
\{F<t\}=\bigcup_{\substack{r\in\mathbb Q\\r<t}}(K\setminus C_r).
$$

第一式由上确界定义得出。对于第二式，若 $x\notin C_r$，由嵌套性，对所有 $q\ge r$，该点均不属于 $C_q$，故 $F(x)\le r<t$；反之，若 $F(x)<t$，取有理数 $r$ 严格介于二者之间，则 $x\notin C_r$。两个集合均为开集，所以 $F$ 连续。

对任意 $n$ 及 $x\in K$，任取有理数 $r<f_n(x)$，则 $x\in U_r\subset C_r$。令 $r$ 从下方趋近 $f_n(x)$，由上确界定义得 $F(x)\ge f_n(x)$。若 $g\in C(K)$ 为该序列任意上界，则在 $U_r$ 上有 $g>r$，由连续性在 $C_r$ 上 $g\ge r$。故对每个 $x$，$g(x)$ 是 $\{r\in\mathbb Q:x\in C_r\}$ 的上界，因而 $g(x)\ge F(x)$。于是 $F$ 是序上确界，充分性得证。

## 118.3 AM 空间与 L∞ 的 Grothendieck 性质

第102章的 Kakutani 表示定理表明，具有序单位且原范数等于序单位范数的实 AM 空间，等距格同构于某紧 Hausdorff 空间的 $C(K;\mathbb R)$。格同构及其逆均保持序关系，故保持存在的序上确界。因此若该 AM 空间可数 Dedekind 完备，则 $C(K;\mathbb R)$ 亦然。由本章定理，$K$ 基本不连通，再由第117章知 $C(K;\mathbb R)$ 具有 Grothendieck 性质。该性质在 Banach 空间的有界线性同构下保持：若 $U:E\to X$ 为同构且 $(\varphi_n)\subset E^*$ 弱星零，则 $(U^{-1})^*\varphi_n$ 在 $X^*$ 中弱星零，故若 $X$ 为 Grothendieck 空间，该像序列也弱零；再用弱连续的 $U^*$ 即得 $(\varphi_n)$ 弱零。故原 AM 空间具有 Grothendieck 性质。

具体地，对任意测度空间 $(\Omega,\mathcal F,\mu)$ 的 $L^\infty(\mu)$，如果非零空间，则常值一给出序单位，范数为本质上确界，且对非负函数有 $\|f\vee g\|_\infty=\max(\|f\|_\infty,\|g\|_\infty)$，恰满足 AM 带序单位条件。若 $(f_n)$ 在序中递增且有上界 $g\in L^\infty$，取可测实代表；把可数个关于 $f_n\le f_{n+1}$、$f_n\le g$ 及各代表本质有界的可测例外零集并成一个可测零集 $N$，便可在 $\Omega\setminus N$ 上逐点取上确界并在 $N$ 上置零。结果为可测函数，在 $\Omega\setminus N$ 上被 $f_1,g$ 夹住，故代表 $L^\infty$ 的元素。对任意其他序上界，利用同样的可数并零集处理即可证明这个上确界是序最小上界。于是 $L^\infty$ 可数 Dedekind 完备。

因此 $L^\infty(\mu;\mathbb R)$ 具有 Grothendieck 性质。对复标量情形，记上述实等距格同构为 $U:L^\infty(\mu;\mathbb R)\to C(K;\mathbb R)$，定义 $U_{\mathbb C}(u+iv)=Uu+iUv$，它显然复线性且双射。由 $\|u\|_\infty,\|v\|_\infty\le\|u+iv\|_\infty$ 及三角不等式，可得 $\|U_{\mathbb C}f\|_\infty\le2\|f\|_\infty$，对其逆也有同样估计，故为有界同构。第117章定理对复空间成立，故复 $L^\infty$ 也具有 Grothendieck 性质。零空间情形直接成立。这里无须假定测度有限或 $\sigma$ 有限，也无须假定 $L^\infty$ 是 $L^1$ 的对偶。

## 118.4 到可分空间的弱紧算子与非紧性实例

由第115章，任意有界线性 $T:L^\infty(\mu)\to Y$，只要 $Y$ 是可分 Banach 空间，便为弱紧算子。特别地，到 $\ell^1$ 的有界算子由于 Schur 性而为紧算子。然而，到 Hilbert 空间的有界算子未必紧。令 $\Omega=[0,1]$ 取 Lebesgue 测度，$r_j$ 为 Rademacher 函数（与二进制位对应的取值 $\pm1$ 函数）。它们在 $L^2[0,1]$ 中正交归一且 $\|r_j\|_\infty=1$。定义

$$
Tf=\left(\int_0^1 f(t)r_j(t)dt\right)_{j\ge1}.
$$

由概率测度上的 Bessel 不等式，$\|Tf\|_{\ell^2}\le\|f\|_{L^2}\le\|f\|_\infty$，故算子有界，目标空间 $\ell^2$ 自反，故算子弱紧。由正交归一性 $Tr_j=e_j$，且 $\|r_j\|_\infty=1$，所以单位球像含有标准基序列，其中不同两项的距离为 $\sqrt2$，无范数收敛子列。因此 $T$ 非紧。

任意 $L^\infty$ 的可分 Banach 商必为自反空间，因此不存在到 $c_0$ 或无限维 $\ell^1$ 的有界线性满射。同理，该空间不存在互补的可分非自反闭子空间；但此结论不排除不具互补性的可分非自反闭子空间。

## 118.5 习题

<div data-mb-exercise="ch118-ex01">

证明每个有序上界的递增序列存在上确界与每个非空、可数且有序上界的集合存在上确界等价。举例说明范数有界的集合未必具有序上界。

</div>

<div data-mb-exercise="ch118-ex02">

在 $C([0,1])$ 上构造一列以常值函数一为上界的递增连续函数，但在 $C([0,1])$ 中没有序上确界。可使用118.1节的论证。

</div>

<div data-mb-exercise="ch118-ex03">

详细证明 118.2节由有理数水平集构造的 $F$ 连续，且为最小连续上界，并说明逐点上确界为何未必满足该条件。

</div>

<div data-mb-exercise="ch118-ex04">

对于一般测度空间，严格证明 $L^\infty$ 的实格的可数 Dedekind 完备性，并说明为何当考虑不可数集合时，不能直接把这个“可数零集并”证明照搬。

</div>

<div data-mb-exercise="ch118-ex05">

验证 Rademacher 系数算子从 $L^\infty[0,1]$ 到 $\ell^2$ 的有界性及非紧性，并证明当目标空间为 $\ell^1$ 时，任意相应的有界算子均紧。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十八章)
