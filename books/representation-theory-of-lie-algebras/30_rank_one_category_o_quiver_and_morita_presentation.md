# 第三十章　一个正则中心块可以只用两个顶点表示

第十五章构造了秩一正则中心块中的两份投射盖，也找到每个方向上一条非零的盖间态射。单独知道几个 Hom 的维数，还不能把整个中心块交给线性代数：必须找出箭头能怎样复合，并证明每组满足这些关系的矩阵都真的来自这个块。本章逐步做到这两件事，最后把一个含无限维李代数模的范畴变成两个有限维空间及两条线性映射。

## 30.1　找出复合为零的那条回路

固定 $m\in\mathbb Z_{\ge0}$，置 $\mu=-m-2$、$c=m(m+2)$。沿用[第十五章](15_rank_one_projective_covers_and_extensions.md)的正则中心块 $\mathcal O_c$，令 $L_+=L(m)$、$L_-=L(\mu)$，相应投射盖记为 $P_+=M(m)$ 与 $P_-=P(\mu)$。把那里的短正合列写为
$$
0\to L_-\xrightarrow{i}P_+\xrightarrow{\pi}L_+\to0,\qquad
0\to P_+\xrightarrow{a}P_-\xrightarrow{q}L_-\to0.
\tag{30.1}
$$
记 $b=iq:P_-\to P_+$。采取乘法即复合的约定，$ba$ 表示先做 $a$ 再做 $b$。令 $P=P_+\oplus P_-$，把 $a,b$ 延拓为 $P$ 上非相应直和分量取零的端同态，记两直和投影为 $e_+,e_-$。

**命题 30.1（五维端代数）。** 代数 $E=\operatorname{End}_{\mathcal O_c}(P)$ 由两个顶点 $+,-$、箭头 $a:+\to-$、$b:-\to+$ 生成。除路径复合的端点条件外，唯一需要的关系是 $ba=0$。一组基为
$$
e_+,e_-,a,b,ab.
\tag{30.2}
$$

**证明。** 第十五章的表示性质给 $\operatorname{Hom}(P_+,X)\simeq X_m$、$\operatorname{Hom}(P_-,X)\simeq X_\mu$。应用于 (30.1) 两端可知，$\operatorname{End}(P_+)$ 一维、$\operatorname{End}(P_-)$ 二维，两条交叉 Hom 各一维。因 $qa=0$，有 $ba=0$。另一方面 $ab=aiq\ne0$，理由是 $q$ 满，而 $a,i$ 是非零单态射。它在 $a(P_+)$ 上为零，所以不是 $P_-$ 上恒等的非零倍数。由这些维数得 (30.2) 是基。现在考虑以箭头的可合成路径为基的路径代数；按 $ba=0$ 取商后，任何长度至少三的路径都包含这段回路，已经为零。长度至多二只剩 (30.2) 的五项。这五项在端代数中线性无关，检查已不存在其他关系。$\square$

这个模型精确地区分了正则块里两种中心幂零动作：在 $P_+$ 上来回得到零，在 $P_-$ 上来回有像 $a i(L_-)$，再做一次才为零。第十五章的 $\Omega-c$ 在 $P_-$ 上就是该回路的非零倍数。此处只在固定秩一正则块计算，不推论其他中心块有同一箭图。

## 30.2　为何两个权空间已经足够

给定 $X\in\mathcal O_c$，令 $\mathsf F(X)=\operatorname{Hom}(P,X)$，右作用规定为 $\phi\cdot g=\phi\circ g$，其中 $g\in E$。这个右模有限维，因为它的两个直和分量就是有限维权空间 $X_m,X_\mu$。

**定理 30.2（投射生成元的箭图模型）。** $\mathsf F$ 给出 $\mathcal O_c$ 与有限维右 $E$-模范畴之间的正合等价。

**证明。** 投射性给 $\mathsf F$ 正合。任一非零 $X$ 有简单商 $L$，因第十四章已知本块对象有限长。取 $L$ 的投射盖并把它到 $L$ 的箭头提升到 $X$。再用长度归纳，从有限个盖的直和满射到 $X\to L$ 的核。把两组箭头一并送入 $X$，像包含核且满射到商，所以总箭头满。每个盖是 $P$ 的直和分量，所以也有 $P$ 的某个有限直和满射到 $X$。对核再做一遍，得到投射呈示 $P^{\oplus r}\to P^{\oplus s}\to X\to0$。

在自由情形 $P^{\oplus s}$，把每个 $P$ 分量的恒等映射送到相应的 $\mathsf F(Y)$ 元素，给出自然双射
$$
\operatorname{Hom}_{\mathcal O_c}(P^{\oplus s},Y)
\cong \operatorname{Hom}_E(E^{\oplus s},\mathsf F(Y)).
$$
对一般 $X$，左边的 $\operatorname{Hom}(X,Y)$ 是投射呈示诱导的两个 Hom 空间之间的核，因为从 $X$ 出发的态射恰是杀掉呈示关系的态射。$\mathsf F$ 保持呈示正合，所以取右边的同一个核就得到 $\operatorname{Hom}_E(\mathsf F(X),\mathsf F(Y))$，证明全忠实。

最后任意有限维右 $E$-模 $V$ 都有有限自由呈示：先从有限个向量空间基元素生成 $V$，自由模的核有限维，再为核选有限个生成元。其关系映射 $E^{\oplus r}\to E^{\oplus s}$ 由自由情形对应于 $P^{\oplus r}\to P^{\oplus s}$；取这个箭头在 $\mathcal O_c$ 中的余核并应用正合函子 $\mathsf F$，便得到 $V$。因此 $\mathsf F$ 本质满。$\square$

这与 [Pavel Etingof，MIT 18.757 第 20 讲，例 20.8](https://ocw.mit.edu/courses/18-757-representations-of-lie-groups-fall-2023/mit18_757_f23_lec20.pdf#page=4) 的秩一箭图描述相符；这里把右模约定和有限呈示的论证写了出来。

## 30.3　先区分箭头本身与箭头作用的方向

对右模 $V$，写 $V_+=Ve_+$、$V_-=Ve_-$。因为 $a=e_-ae_+$，右乘 $a$ 是 $u:V_-\to V_+$；右乘 $b$ 是 $v:V_+\to V_-$。这两个方向与原来 $a,b$ 在 $P$ 的直和分量间的方向相反。$ba=0$ 给 $uv=0$，并不要求 $vu=0$。反之给两个空间及这两条映射，右乘 $ab$ 定为 $vu$，各路径关系都由 $uv=0$ 推出，故得到唯一的右模作用。右模态射就是两边的线性映射分别与 $u,v$ 交换。

这里两顶点的向量空间在 $\mathsf F(X)$ 中确实是 $X_m,X_\mu$，但仅记录两个维数会漏掉 $u,v$。例如 $\mathsf F(P_+)$ 的两个顶点都一维，$u=0,v=1$；而 $L_+\oplus L_-$ 的两个顶点也是一维，却两条箭头全为零。下一章会用具体的投射呈示看清，这个差别如何在二阶扩张里出现。

## 习题

[查看本章题解](SOLUTIONS.md#第三十章)

<div data-mb-exercise="ch30-ex01">

**练习 30.1。** 在 (30.2) 的基下求 $J=\operatorname{span}\{a,b,ab\}$ 的幂以及 $E$ 的中心。说明为何对易于两个顶点幂等元的元素没有 $a,b$ 分量。

</div>

<div data-mb-exercise="ch30-ex02">

**练习 30.2。** 直接用预复合计算 $\mathsf F(P_+)$、$\mathsf F(P_-)$ 的两个顶点和箭头。在 $\mathsf F(P_-)$ 的负顶点依次取基 $e_-,ab$，写出 $u,v$ 的矩阵。

</div>

<div data-mb-exercise="ch30-ex03">

**练习 30.3。** 分类两个顶点都一维的右模，分别判断它对应直和、$P_+$，还是 $P_-/a i(L_-)$。要核对哪一个顶点是子模、哪一个是商。

</div>

<div data-mb-exercise="ch30-ex04">

**练习 30.4。** 不调用李代数简单模分类，只用 $J$ 的幂和商 $E/J$ 证明这个箭图只有两个简单右模。

</div>

<div data-mb-exercise="ch30-ex05">

**练习 30.5。** 取 $V_+=\mathbb C^2$、$V_-=\mathbb C^3$，$u(x,y,z)=(x,0)$、$v(r,s)=(0,r,0)$。证明 $uv=0$，并分解成 $\mathsf F(P_-),\mathsf F(L_+),\mathsf F(L_-)$ 的直和。

</div>
