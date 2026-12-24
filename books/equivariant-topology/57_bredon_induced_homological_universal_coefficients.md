# 第五十七章　诱导协变系数与 Bredon 同调的泛系数定理

第五十四章利用右伴随余诱导逆变系数，把 Bredon 上同调变为指定固定空间的普通上同调。现在可在协变系数方向构造一个与平衡张量相容的诱导系数系统，从而使 Bredon 同调直接读出相同固定空间的普通同调。然而对有限自由整数链复形换成任意阿贝尔群系数时，边界取核不一定与张量交换，引入的 Tor 项恰好描述这一差异。本章证明诱导协变系数的固定空间公式及同调版泛系数短正合列，并用挠群的小例子区分张量项和 Tor 项分别在哪个次数出现。

## 57.1　诱导协变系数

取有限群 $G$、子群 $H$ 及阿贝尔群 $A$。规定协变系数系统
$$
J_H(A)(G/K)=\mathbb Z[\operatorname{Hom}_{\mathcal O_G}(G/H,G/K)]\otimes A.
\tag{57.1}
$$
沿箭头 $v:G/K\to G/L$，发送 $[u]\otimes a$ 到 $[v\circ u]\otimes a$，因此复合与恒等由箭头结合律保证。该方向与第五十四章的 $I_H(A)$ 相反：$I_H(A)$ 在同一个箭头集上取函数，$J_H(A)$ 则取有限线性组合。

**命题 57.1（诱导协变系数的平衡张量）。** 对任意逆变系数系统 $U$，存在自然同构
$$
U\otimes_{\mathcal O_G}J_H(A)
\cong U(G/H)\otimes A.
\tag{57.2}
$$

**证明。** 对对象 $G/K$ 中 $x\in U(G/K)$、箭头 $u:G/H\to G/K$ 与 $a\in A$，定义
$$
x\otimes([u]\otimes a)\longmapsto U(u)x\otimes a.
$$
若再有 $v:G/K\to G/L$，平衡关系把 $U(v)y\otimes([u]\otimes a)$ 与 $y\otimes([v\circ u]\otimes a)$ 识别；两者经上述映射的像相等，因为 $U(u)U(v)=U(v\circ u)$。所以映射良定义。反向将 $z\otimes a$ 送到对象 $G/H$ 中的 $z\otimes([\operatorname{id}]\otimes a)$。按箭头 $u$ 的平衡关系，任意生成元与该逆映射作用于其原像的元素相同，故两映射互逆。自然性由公式得到。证毕。

**定理 57.2（诱导系数的固定同调）。** 对有限无反转 $G$-复形 $X$，
$$
H_q^G(X;J_H(A))\cong H_q(X^H;A)
\tag{57.3}
$$
自然成立。

**证明。** 将命题 57.1 应用于每次固定链系数系统 $\underline C_q(X)$，所得链群同构为
$$
\underline C_q(X)\otimes_{\mathcal O_G}J_H(A)
\cong C_q(X^H;\mathbb Z)\otimes A.
$$
边界作为自然变换与 (57.2) 相容，因此得到链复形同构；取同调即为 (57.3)。沿连续等变映射的自然性可先在单纯映射上验证，再使用上一章的细分比较。证毕。

例如 $H=G$ 时，$J_G(A)$ 仅在全固定对象上取 $A$，读出整个全群固定空间；$H$ 为单位子群时读出原空间的普通同调。

## 57.2　换系数时的链核

考虑固定子复形的普通有限自由整数链复形 $C_*$，记 $Z_n,B_n,H_n$ 如 (55.1)，均用未增广链。已知
$$
0\to Z_n\to C_n\to B_{n-1}\to0
\tag{57.4}
$$
有分裂，因为 $B_{n-1}$ 为有限生成自由阿贝尔群。张量 $A$ 后仍有分裂短正合列
$$
0\to Z_n\otimes A\to C_n\otimes A\to B_{n-1}\otimes A\to0.
\tag{57.5}
$$
与之不同，$B_{n-1}\subseteq Z_{n-1}$ 的包含张量后可能失去单射性。为刻画其核，用长度一自由分解
$$
0\to B_{n-1}\to Z_{n-1}\to H_{n-1}\to0
$$
定义
$$
\operatorname{Tor}_1^{\mathbb Z}(H_{n-1},A)
=\ker(B_{n-1}\otimes A\to Z_{n-1}\otimes A).
\tag{57.6}
$$
它与通常的投射分解定义相同；分解的无关性可由第五十二章的比较论证在普通阿贝尔群范畴中导出：任意两个覆盖恒等的比较链映射链同伦，张量后仍链同伦，故取同调得到同构。

## 57.3　同调版泛系数短正合列

**定理 57.3（自由整数链复形的同调泛系数列）。** 对上述链复形及任意阿贝尔群 $A$，有自然短正合序列
$$
0\to H_n\otimes A\longrightarrow
H_n(C_*\otimes A)
\longrightarrow \operatorname{Tor}_1^{\mathbb Z}(H_{n-1},A)\to0.
\tag{57.7}
$$
它作为阿贝尔群短正合可作非自然分裂。

**证明。** 由于原边界在 $C_n\to C_{n-1}$ 可分解为先投影到 $B_{n-1}$ 再包含到 $Z_{n-1}$、再包含到 $C_{n-1}$，张量后最后一个包含仍单射（由 (57.5) 的次数 $n-1$ 情形）。因此 $C_n\otimes A$ 中的闭链在投影到 $B_{n-1}\otimes A$ 后恰落在 (57.6) 所给的核内。任一该核元素由 (57.5) 的满射提升到 $C_n\otimes A$，其边界由上述分解为零，故该核是闭链向外的满射像。张量链边界在 $Z_n\otimes A$ 中，向 $B_{n-1}\otimes A$ 的投影将它送到零，故该满射下降至 $H_n(C_*\otimes A)$，自然性来自链映射与边界因子分解相容。
其核由来自 $Z_n\otimes A$ 的闭链组成，因为 (57.5) 说明投影核就是此子群。而所有张量链边界在该子群中的像，恰为 $B_n\otimes A\to Z_n\otimes A$ 的像：$C_{n+1}\otimes A\to B_n\otimes A$ 满射，且后续是此包含。因此核为
$$
(Z_n\otimes A)/\operatorname{im}(B_n\otimes A\to Z_n\otimes A)
\cong (Z_n/B_n)\otimes A=H_n\otimes A,
$$
同构由普通张量的右正合性给出。各构造自然，所以得到所述自然短正合。
选择 (57.5) 的分裂，给 $B_{n-1}\otimes A$ 到 $C_n\otimes A$ 的右逆；限制到 (57.6) 的核时，其像闭，因此再取同调类便得到右端到中间群的一个群同态右逆。这证明可分裂，但依赖于自由子群补空间的选择，并不提供自然分裂。证毕。

当 $n=0$，约定 $H_{-1}=0$，故 Tor 项消失，$H_0(C\otimes A)\cong H_0(C)\otimes A$。

## 57.4　回到 Bredon 同调

**定理 57.4（诱导系数的泛系数序列）。** 对有限无反转 $G$-复形，存在自然短正合
$$
\begin{aligned}
0\to H_n(X^H;\mathbb Z)\otimes A
&\longrightarrow H_n^G(X;J_H(A))\\
&\longrightarrow\operatorname{Tor}_1^{\mathbb Z}(H_{n-1}(X^H;\mathbb Z),A)\to0,
\end{aligned}
\tag{57.8}
$$
并可作非自然分裂。

**证明。** 定理 57.2 的链复形同构把中间同调识别为固定子复形的普通 $A$ 系数同调；其整数链复形有限自由，所以应用定理 57.3 即得结论。两处自然性也随同构相容，非自然分裂由定理 57.3 中的自由补空间选取得到。证毕。

若整数固定同调有有限生成分解
$$
H_n(X^H;\mathbb Z)
\cong\mathbb Z^{r_n}\oplus\bigoplus_i\mathbb Z/d_{n,i}\mathbb Z,
$$
则从 $0\to\mathbb Z\xrightarrow{d}\mathbb Z\to\mathbb Z/d\to0$ 取张量得
$$
(\mathbb Z/d)\otimes A=A/dA,\qquad
\operatorname{Tor}_1^{\mathbb Z}(\mathbb Z/d,A)=A[d].
$$
自由群张量给若干份 $A$ 且 Tor 为零；有限直和保留这些公式。因此 (57.8) 给非自然的群同构
$$
H_n^G(X;J_H(A))\cong
A^{r_n}\oplus\bigoplus_i A/d_{n,i}A
\oplus\bigoplus_j A[d_{n-1,j}].
\tag{57.9}
$$
特别注意，上同调公式 (55.10) 的同次数贡献来自 $A[d_{n,i}]$ 而低一次的 Ext 来自 $A/d_{n-1,j}A$；这里则恰好相反。它们不是可互换的表达式。

**例 57.5（射影平面的张量和 Tor）。** 设 $X^H$ 为 $\mathbb RP^2$，整数同调为 $H_0=\mathbb Z$、$H_1=\mathbb Z/2$、$H_2=0$。取 $A=\mathbb Z/2$ 时，零次为 $A$，一次由 $(\mathbb Z/2)\otimes A=A$ 得 $A$，二次虽整数同调零，却由 $\operatorname{Tor}_1(\mathbb Z/2,A)=A$ 得非零二次群。更高次两项均零。若取 $A=\mathbb Q/\mathbb Z$，乘二满射使一次张量群 $A/2A$ 消失，而二次 Tor 项 $A[2]\cong\mathbb Z/2$ 仍非零。这具体说明可除系数不等于平坦系数：它可以让 Ext 消失，但并不自动让 Tor 消失。

## 习题

<div data-mb-exercise="ch57-ex01" data-mb-answer="ch57-ex01-answer">

**习题 57.1。** 用 (57.2) 直接计算 $R_K\otimes_{\mathcal O_G}J_H(A)$，并用命题 56.2 核对结果。

</div>

<div data-mb-exercise="ch57-ex02" data-mb-answer="ch57-ex02-answer">

**习题 57.2。** 令 $A=\mathbb Z/6$，计算 $(\mathbb Z/4)\otimes A$ 与 $\operatorname{Tor}_1^{\mathbb Z}(\mathbb Z/4,A)$。

</div>

<div data-mb-exercise="ch57-ex03" data-mb-answer="ch57-ex03-answer">

**习题 57.3。** 固定空间的整数同调满足 $H_1=\mathbb Z/2$、$H_2=\mathbb Z^2\oplus\mathbb Z/3$。取 $A=\mathbb Z/6$，计算二次诱导 Bredon 同调。

</div>

<div data-mb-exercise="ch57-ex04" data-mb-answer="ch57-ex04-answer">

**习题 57.4。** 若 $A=\mathbb Q$，证明 (57.8) 的 Tor 项消失，并用固定空间整数同调的自由秩给出诱导 Bredon 同调维数。

</div>

<div data-mb-exercise="ch57-ex05" data-mb-answer="ch57-ex05-answer">

**习题 57.5。** 设有限无反转复形 $X$ 的某个固定空间 $X^H$ 非空且可收缩。证明对任意 $A$，诱导协变系数 $J_H(A)$ 的 Bredon 同调只在零次可能非零，计算该次群。

</div>

[查看本章题解](SOLUTIONS.md#第五十七章)
