# 第十五章　为两个简单最高权模构造投射盖

固定上一章允许非平凡扩张的一个中心块。它有一个有限维的简单模和一个无限维的简单模。若只知道二者都是最高权模，还不能看出有哪些短正合列会把它们接起来。本章通过一个可指定的权向量构造投射模，再从投射盖的核读出四种简单模扩张。关键是先分清哪些向量沿满射可以自由提升：块内权的上界恰好给出两种不同的生成关系。

## 15.1　两个投射模分别代表什么

取 $m\in\mathbb Z_{\ge0}$，记 $\mu=-m-2$、$c=m(m+2)$，只在 $\mathcal O_c$ 内讨论。由第十四章及两个简单因子的权支撑，任意对象的权都在 $m,m-2,\ldots$。特别地，任何权 $m$ 的向量都被 $e$ 杀掉，任何权 $\mu$ 的向量都被 $e^{m+2}$ 杀掉。取给定权空间是正合函子，所以如果某个模 $P$ 满足 $\operatorname{Hom}_U(P,V)\cong V_\nu$（关于 $V$ 自然），那么 $\operatorname{Hom}_U(P,-)$ 保持满射，即 $P$ 在此范畴中投射。称从投射模到简单模的满射是**投射盖**（也称射影盖），如果没有真子模能在该满射下仍映满目标。

**命题 15.1（有限维简单模的盖）。** $M(m)$ 代表权 $m$ 的向量。自然满射 $M(m)\to L(m)$ 是投射盖，核是 $M(\mu)=L(\mu)$。

**证明。** 指定最高向量的像便确定且唯一确定 Verma 模的映射；权 $m$ 处的向量自动是最高向量，故得到所述代表性质。第十章的子模计算说明 $M(m)$ 恰有一个非零真子模，由 $f^{m+1}$ 作用于最高向量生成；它等于 $M(\mu)$，且其在 $L(m)$ 中的像为零。因此没有真子模仍满射。$\square$

**命题 15.2（无限维简单模的盖）。** 存在一个模 $P(\mu)$，代表 $\mathcal O_c$ 中权 $\mu$ 的向量。它有不分裂列
$$
0\longrightarrow M(m)\longrightarrow P(\mu)\longrightarrow L(\mu)\longrightarrow0,
\tag{15.1}
$$
右端的满射是投射盖。

**证明。** 令 $\mathfrak b=\operatorname{span}\{h,e\}$。先造一个有限维 $\mathfrak b$-模 $B$，基为 $z_0,\ldots,z_{m+1}$，满足
$$
h z_i=(\mu+2i)z_i,\qquad
e z_i=z_{i+1}\ (i<m+1),\qquad e z_{m+1}=0 .
$$
它满足 $[h,e]=2e$，因此确是 $\mathfrak b$-模。令 $Q=U\otimes_{U(\mathfrak b)}B$，仍记 $1\otimes z_i$ 为 $z_i$。PBW 说明 $U$ 作为右 $U(\mathfrak b)$-模以 $f^j$（$j\ge0$）为自由基，故 $Q$ 的基为 $f^jz_i$。其所有权不超过 $m$，且在 $m+2\mathbb Z$ 中；$e$ 每次升权 $2$，故局部幂零，$Q$ 由有限个 $z_i$ 生成并属于 $\mathcal O$。给任意 $V\in\mathcal O_c$ 的 $v\in V_\mu$，可以唯一规定 $z_i\mapsto e^iv$，因为 $e^{m+2}v=0$。这给出 $B$ 到 $V$ 的 $\mathfrak b$-线性映射，延拓公式 $u\otimes z_i\mapsto u e^iv$ 给出唯一的 $U$-线性映射。由第十四章，不同中心块之间的映射为零，故 $P(\mu)=Q^{[c]}$ 代表该权空间。

为确定这个块的结构，把 $B$ 按 $\operatorname{span}\{z_i,z_{i+1},\ldots,z_{m+1}\}$ 从上往下滤过。相邻商是一维，权 $\mu+2i$ 且 $e$ 作用为零。由右自由性，诱导到 $U$ 后仍正合；每个相邻商就是 $M(\mu+2i)$。只有端点 $i=0,m+1$ 的中心值等于 $c$，从 $Q$ 逐层投影到 $P(\mu)$，保留下来的正是子模 $M(m)$ 和商 $M(\mu)=L(\mu)$，得到 (15.1)。

根据代表性质，$\operatorname{Hom}_U(P(\mu),L(m))=0$，因为 $L(m)_\mu=0$；但若 (15.1) 分裂，就能投影到 $M(m)$ 再满射到 $L(m)$，矛盾。又 $\operatorname{Hom}_U(P(\mu),L(\mu))$ 一维。有限长模的每个真子模都包含在一个极大真子模中，而相应简单商只能是 $L(\mu)$，其所有非零商映射比例相同。因此极大真子模唯一，正是 (15.1) 的核。这证明它是投射盖。$\square$

## 15.2　在盖上看见中心的幂零部分

记 $\pi:Q\to P(\mu)$ 为中心投影，$u=\pi z_0$，$v=z_{m+1}$（这个最高向量已在 $M(m)$ 子模内）。因为 $e^m\pi z_1=v$，且商 $L(\mu)$ 没有权 $\mu+2=-m$，故 $\pi z_1$ 在 $M(m)$ 的权 $-m$ 空间里，是 $f^mv$ 的某个倍数。用 $M(m)$ 的升降公式得到 $e^m f^m v=(m!)^2 v$，所以
$$
(\Omega-c)u=4 f\pi z_1=\frac{4}{(m!)^2}f^{m+1}v\ne0 .
\tag{15.2}
$$
$\Omega-c$ 在 (15.1) 的子模与商上均为零，故其平方为零；它的像是 $M(m)$ 中由 $f^{m+1}v$ 生成的 $L(\mu)$，因为 $u$ 生成 $P(\mu)$：$z_0$ 生成 $Q$，投影又是满的。这样得到三个简单因子，从内到外依次为 $L(\mu),L(m),L(\mu)$。这不只记住中心的一个数；即使标量已确定，作用仍可有非零的幂零部分。

同一个投射盖在 [Pavel Etingof，MIT 18.757 第20讲，例20.8](https://ocw.mit.edu/courses/18-757-representations-of-lie-groups-fall-2023/mit18_757_f23_lec20.pdf) 用 Verma 模的张量积构造。这里是直接从权 $\mu$ 的向量的普遍性质得到的，不调用一般的 BGG 互反公式。

## 15.3　用盖的核计算扩张

对两个对象 $A,B$，$\operatorname{Ext}^1_{\mathcal O_c}(A,B)$ 由短正合列 $0\to B\to E\to A\to0$ 的等价类构成；等价要求在 $A,B$ 上都为恒等。这里只比较该权模范畴内部的扩张，不把任意其上 $h$ 可能不可对角化的 $U$-模扩张混进来。

设 $0\to K\to P\to A\to0$ 中 $P$ 投射。面对任一扩张，把 $P\to A$ 提升到 $P\to E$；限制到 $K$ 就得到 $\phi:K\to B$。改选提升恰能给 $\phi$ 加上某个 $P\to B$ 在 $K$ 上的限制。反过来用任意这样的 $\phi$ 构造
$$
E_\phi=(B\oplus P)/\{(-\phi(k),k):k\in K\}.
$$
第一分量 $B$ 注入，第二分量再投向 $A$ 得满射，且核是该 $B$ 的像。若从已有扩张的提升得到 $\phi$，由向 $E$ 的加和映射诱导出 $E_\phi\to E$；在两端为恒等，故是同构。加和两扩张时，先沿 $A\to A\oplus A$ 取拉回，再沿 $B\oplus B\to B$ 的加法取推送；对 $P$ 的提升成对取，限制到 $K$ 后对应 $\phi+\psi$。标量倍亦对应在 $B$ 上乘标量。因此
$$
\operatorname{Ext}^1_{\mathcal O_c}(A,B)
  \simeq
  \operatorname{Hom}_U(K,B)\big/\operatorname{res}\operatorname{Hom}_U(P,B).
\tag{15.3}
$$

**推论 15.3（简单模的两种非平凡方向）。** 在这个块中，两个简单模的自身扩张均为零，不同简单模相互扩张的空间在每个方向均为一维。

**证明。** 对 $A=L(m)$，$K=L(\mu)$。取 $B=L(m)$ 时 $\operatorname{Hom}(K,B)=0$（不同简单模之间无非零态射）；取 $B=L(\mu)$ 时 $\operatorname{Hom}(K,B)=\mathbb C$，且 $\operatorname{Hom}(M(m),B)\cong B_m=0$。这里简单最高权模的自同态由最高向量上的标量唯一确定。对 $A=L(\mu)$，$K=M(m)$，所以 $\operatorname{Hom}(K,B)\cong B_m$。当 $B=L(\mu)$ 时它为零；当 $B=L(m)$ 时它是一维，但 $\operatorname{Hom}(P(\mu),B)\cong B_\mu=0$。代入 (15.3) 即得。$\square$

两个方向的代表也由此得出：$0\to L(\mu)\to M(m)\to L(m)\to0$ 是一个方向；另一个方向将 (15.1) 沿 $M(m)\twoheadrightarrow L(m)$ 推送，即把 $P(\mu)$ 除以最内层 $L(\mu)$。它们都不是直和，但核与商的次序相反。

## 习题

[查看本章题解](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 取 $m=0$，写出诱导模 $Q$ 的两条 PBW 链，证明没有其他中心块要投影掉。计算在 $z_0$ 上 $\Omega$ 的作用，并从该值再证 (15.1) 不分裂。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 取 $m=2$。列出 $Q$ 的四个 Verma 商及其中心值；利用这些商给出一个消去 $\Omega$ 的多项式，再构造投影到 $P(-4)$ 的多项式并核对它在两个幂因子上的同余。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 对任意 $m\ge1$，用代表性质求 $\operatorname{End}_U(P(\mu))$ 的维数。证明它作为代数同构于 $\mathbb C[t]/(t^2)$，给出 $t$ 对应的算子。用同样的性质求 $\operatorname{End}_U(M(m))$。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 记 $j:M(m)\to P(\mu)$ 为 (15.1) 中的嵌入，记 $q:P(\mu)\to L(\mu)$ 为商映射，$i:L(\mu)\to M(m)$ 为奇异向量生成的子模嵌入。分别计算 $\operatorname{Hom}_U(M(m),P(\mu))$ 与反向的空间，证明 $j$ 与 $iq$ 给其基；再比较两个复合的零与非零情况。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 取 $m=1$，对每个 $a\in\mathbb C$ 把 $0\to L(-3)\to M(1)\to L(1)\to0$ 沿 $a\,\mathrm{id}_{L(-3)}$ 推送。直接用最高向量 $v$ 的 $f^2v$ 说明 $a=0$ 的列分裂、$a\ne0$ 的列不分裂，且不同 $a$ 在固定两端标记时不等价。再判断非零 $a$ 的中间模作为无标记模是否彼此同构。

</div>
