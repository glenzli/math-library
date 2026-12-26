# 第三章　在 Frobenius 子环上把算子写成矩阵

在 $\mathbb F_2[X]$ 中，每个多项式唯一写作 $a(X^2)+Xb(X^2)$。若只允许乘上 $X^2$ 的多项式，这个无限维空间就有了两个基向量 $1,X$，而通常导数把第二个送到第一个、把第一个送到零。把 $X^2$ 换成更高次的 Frobenius 幂，可以得到更多矩阵算子。本章证明这些层合起来恰好是所有有限阶微分算子。

## 3.1 Frobenius 的像子环给出一组余数基

设 $k$ 为特征 $p>0$ 的完美域，$B=k[X_1,\ldots,X_n]$，$n\ge1$。完美性在这里指对每个 $c\in k$ 都有 $p$ 次根属于 $k$。对 $e\ge0$，记 $q=p^e$ 与
$$
 C_e=k[X_1^q,\ldots,X_n^q]\subseteq B,\qquad E_e=\operatorname{End}_{C_e}(B).
$$
在特征 $p$ 下取 $q$ 次幂保持加法与乘法，完美性又使每个系数有 $q$ 次根，因此 $C_e=B^q$，正是 $e$ 次迭代 Frobenius 的像。

把每个单项式的第 $j$ 个指数唯一写成 $q b_j+a_j$，其中 $b_j\ge0,\ 0\le a_j<q$。指数余数不同的项不会抵消，所以 $B$ 作为 $C_e$ 模是自由的，基为
$$
 \{\mathbf X^\alpha:0\le\alpha_j<q\text{ 对每个 }j\}.
\tag{3.1}
$$
余数组合共 $q^n$ 种，因此选择基序后 $E_e$ 可识别为 $M_{q^n}(C_e)$。$E_e$ 也可由左侧复合 $M_b$ 看成一个 $B$-模，因为乘法算子是 $C_e$-线性的。

## 3.2 这一层恰由一盒 Hasse 导数组成

**定理 3.1（Frobenius 层的标准形）。** $E_e$ 由所有满足 $0\le\alpha_j<q$ 的 $\partial^{[\alpha]}$ 作为 $B$-自由基。也就是说，每个 $C_e$-线性算子唯一写成
$$
 \sum_{0\le\alpha_j<q}M_{a_\alpha}\partial^{[\alpha]},\qquad a_\alpha\in B.
\tag{3.2}
$$
特别地，$E_e$ 中的每个算子都具有有限阶，且阶至多 $n(q-1)$。

**证明。** 若 $c\in C_e$，则 $c(\mathbf X+\mathbf T)$ 只含 $\mathbf T$ 指数逐项为 $q$ 倍数的项。这是因为 $(X_j+T_j)^q=X_j^q+T_j^q$。故 $\partial^{[\beta]}c=0$，只要 $\beta\ne0$ 且 $0\le\beta_j<q$ 对每个 $j$ 成立。对盒内的 $\alpha$ 用 (1.4)，所有 $\beta+\gamma=\alpha$ 中 $\beta\ne0$ 的项在对 $cf$ 求 Hasse 导数时都消失，留下 $\partial^{[\alpha]}(cf)=c\partial^{[\alpha]}(f)$。因此 (3.2) 中的各项都是 $C_e$-线性的。

反过来，取任意 $D\in E_e$，按总次数递增，对基 (3.1) 的单项式应用第二章的消元规则。若 $|\alpha|>|\beta|$，或同次且 $\alpha\ne\beta$，则 $\partial^{[\alpha]}(\mathbf X^\beta)=0$；若指标相等则值为 $1$。逐次取 $a_\beta$ 使 (3.2) 与 $D$ 在这些基元素上相等。因为两侧 $C_e$-线性，在基上相等就给出整个算子相等。每次选择都唯一，故 (3.2) 唯一。最后每个盒内指标满足 $|\alpha|\le n(q-1)$，由阶数的定义与第一章的乘系数结论得到所需上界。$\square$

**例题 3.2（余数基上的矩阵单位）。** 当 $p=2,n=1,e=1$，基为 $1,X$，依次用下标 $0,1$ 表示两个位置。令 $D=\partial^{[1]}$，则 $D(1)=0,D(X)=1$。故 $D$ 就是矩阵单位 $E_{0,1}$，它只把编号 $1$ 的基元素送到编号 $0$ 的基元素。两个对角投影与余下的矩阵单位可取
$$
 P_0=1-M_XD,\qquad P_1=M_XD,\qquad E_{1,0}=M_XP_0 .
$$
这些等式可逐一在 $1,X$ 上核对。左侧乘 $X$ 的算子本身又不同，它将 $1$ 送到 $X$，而将 $X$ 送到 $X^2\cdot1$，所以其矩阵的第二列有来自 $C_1$ 的系数 $X^2$。

## 3.3 层数不能用有限个算子耗尽

**推论 3.3（有限阶算子环是严格上升的并）。** 令 $\mathcal D=\bigcup_{r\ge0}\mathcal D_r$，则
$$
 \mathcal D=\bigcup_{e\ge0}E_e,\qquad
 E_0\subsetneq E_1\subsetneq E_2\subsetneq\cdots .
\tag{3.3}
$$
因此即使允许所有乘法算子参与，也不存在只添加有限个算子就生成 $\mathcal D$ 的做法。

**证明。** 定理 3.1 已证明每个 $E_e$ 都包含于 $\mathcal D$。若 $D\in\mathcal D_r$，选 $q=p^e>r$，那么定理 2.2 的展开中每个非零系数的指标满足 $\alpha_j\le r<q$。所以 $D\in E_e$。因为 $C_{e+1}\subseteq C_e$，一个 $C_e$-线性算子也 $C_{e+1}$-线性，得到层的包含。

为证严格，取 $D=\partial^{[q\mathbf e_1]}$，其中 $\mathbf e_1$ 为第一个坐标指标。因为 $q<pq$，定理 3.1 给出 $D\in E_{e+1}$。若 $D$ 也 $C_e$-线性，就应有 $D(X_1^q)=X_1^qD(1)=0$，但由 (1.3) 知实际值为 $1$。故每个包含都严格。给定有限个算子，它们同属于某个 $E_e$，且所有乘法算子也在这一层。该层为环，所以这些算子无论如何相加相乘，都不会产生 $E_{e+1}\setminus E_e$ 中的元素。$\square$

正特征的这种算子环描述亦见 [Benito、Faber 与 Smith，〈Measuring Singularities with Frobenius: The Basics〉，例 3.35 与命题 3.36](https://verso.mat.uam.es/~GALAR/angelica.benito/pdf/BFK_Frobenius.pdf#page=22)。这里用多项式的余数基证明了各层的具体矩阵坐标。

## 习题

[本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1。** 取 $B=\mathbb F_3[X,Y]$、$e=1$。列出 (3.1) 的基，计算 $E_1$ 作为 $C_1$-模与作为 $B$-模的秩。找一个算子说明最坏情形的阶数上界可以达到。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2。** 在例题 3.2 的基 $1,X$ 下，写出 $M_X$ 与 $\partial$ 的矩阵，再以矩阵乘法验证 $[\partial,M_X]=1$。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3。** 取 $B=\mathbb F_2[X]$。求 $\partial^{[4]}$ 第一次出现的 $E_e$ 层，并由它作用在 $1$ 和 $X^4$ 上的值排除更早的层。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4。** 在 $B=\mathbb F_3[X]$ 的 $C_1$ 基 $1,X,X^2$ 下，分别用 Hasse 导数和乘法写出只将 $X^2$ 送到 $X^2$ 的对角投影，以及只将 $X$ 送到 $1$ 的矩阵单位。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5。** 取非完美域 $k=\mathbb F_p(u)$、$B=k[X]$。在系数上作 $d/du$，并规定 $D(X)=0$。证明 $D$ 对 $B^p$ 线性，却不是 $k$-线性。这表明若直接用 $B^p$ 作系数环，哪一步需要完美性假设？

</div>
