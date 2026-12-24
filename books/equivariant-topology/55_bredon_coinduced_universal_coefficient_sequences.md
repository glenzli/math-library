# 第五十五章　余诱导 Bredon 上同调的整系数泛系数序列

上一章证明余诱导系数系统恰把某个指定固定空间的普通上同调读出来。在整系数下，普通上同调与普通同调并非简单地取群对偶：同调中的挠元会通过扩张群影响高一次上同调。本章直接在固定子复形的有限自由链复形上证明泛系数短正合列，区分自然的同态和依赖选择的分裂，再把结果送回余诱导 Bredon 上同调。这样可以直接从固定空间的整数同调群计算一大类非恒定轨道系数上的答案，并明确不能把这种公式误用到任意系数系统上。

## 55.1　自由链与上链的闭条件

对固定子复形 $X^H$ 取未增广普通整数单纯链复形 $C_*$. 每个链群有限生成自由阿贝尔群，令
$$
Z_n=\ker(\partial:C_n\to C_{n-1}),\quad
B_n=\operatorname{im}(\partial:C_{n+1}\to C_n),\quad
H_n=Z_n/B_n.
\tag{55.1}
$$
约定 $B_{-1}=Z_{-1}=0$。子群 $Z_n,B_n$ 均为有限生成自由阿贝尔群（有限生成自由整数格的子群仍自由，可用 Smith 标准形验证）。特别有短正合
$$
0\to Z_n\to C_n\xrightarrow{\partial} B_{n-1}\to0,
\tag{55.2}
$$
因右端自由可选择分裂。但这一分裂一般不自然，不应固定为某个由数学对象唯一决定的同态。

上链群 $C^n=\operatorname{Hom}(C_n,A)$，微分为 $d\varphi=\varphi\partial$。一个上链 $\varphi$ 闭，恰等价于它在 $B_n$ 上为零。因此限制到 $Z_n$ 后，可下降为同态 $H_n\to A$。

**命题 55.1（上同调到同调对偶的自然满射）。** 映射
$$
\pi:H^n(\operatorname{Hom}(C_*,A))\to\operatorname{Hom}(H_n,A),
\qquad
[\varphi]\mapsto([z]\mapsto\varphi(z))
\tag{55.3}
$$
良定义、自然且满射。

**证明。** 闭上链在 $B_n$ 上为零，所以其对 $H_n$ 的取值良定义。若 $\varphi$ 改变一个上边界 $\psi\partial$，则该差在 $Z_n$ 上恒为零，因此不改变右侧同态。链映射和系数同态都与取限制和取商交换，所以 $\pi$ 自然。给任意 $\lambda:H_n\to A$，先复合商映射得到 $Z_n\to A$ 且在 $B_n$ 上为零，再利用 (55.2) 的分裂将其延拓到 $C_n$（例如对所选补自由子群取零）。所得上链仍在 $B_n$ 上为零，故闭，其上同调类映到 $\lambda$。于是满射。证毕。

## 55.2　零限制部分由 Ext 计数

**定理 55.2（普通整系数泛系数短正合列）。** 对上述有限自由链复形及任意阿贝尔群 $A$，有自然短正合
$$
0\to\operatorname{Ext}_{\mathbb Z}^1(H_{n-1},A)
\longrightarrow H^n(\operatorname{Hom}(C_*,A))
\xrightarrow{\pi}\operatorname{Hom}(H_n,A)\to0.
\tag{55.4}
$$
它可分裂为阿贝尔群直和，但分裂一般不自然。

**证明。** 若上同调类属于 $\ker\pi$，取闭上链 $\varphi$ 代表它；由 (55.3) 它在整个 $Z_n$ 上为零。于是由 (55.2) 有唯一 $\alpha:B_{n-1}\to A$，使 $\varphi=\alpha\partial$。反过来每个这样的 $\alpha$ 都给一个闭上链且其限制为零。两个 $\alpha,\alpha'$ 给相同上同调类，当且仅当 $(\alpha-\alpha')\partial=\psi\partial$ 对某个 $\psi:C_{n-1}\to A$ 成立；由于 $\partial:C_n\to B_{n-1}$ 满射，这就等价于 $\alpha-\alpha'$ 是 $\psi$ 对 $B_{n-1}$ 的限制。因此
$$
\ker\pi\cong
\operatorname{coker}\bigl(
\operatorname{Hom}(C_{n-1},A)
\to\operatorname{Hom}(B_{n-1},A)\bigr).
\tag{55.5}
$$
由 (55.2) 在次数 $n-1$ 的分裂，每个 $Z_{n-1}\to A$ 都可延拓到 $C_{n-1}$，所以 (55.5) 中的像也恰是 $\operatorname{Hom}(Z_{n-1},A)$ 的限制像。而
$$
0\to B_{n-1}\to Z_{n-1}\to H_{n-1}\to0
\tag{55.6}
$$
为长度一的自由分解，按 Ext 的投射分解定义，其一阶 Ext 就是上述余核。这就给 (55.4) 的左端与自然单射，正合性由命题 55.1 的满射结论给出。自然性亦可直接从 $\alpha\mapsto[\alpha\partial]$ 及各链映射在边界、闭链的限制方块交换得到。
最后任选 (55.2) 的分裂，得到投影 $p:C_n\to Z_n$，然后把 $\lambda:H_n\to A$ 送到由 $\lambda\circ(Z_n\to H_n)\circ p$ 定义的闭上链之类。这个构造是群同态且为 $\pi$ 的右逆，故短正合可分裂。但 $p$ 来源于任选自由补空间，未赋予自然选择，所以这里不宣称自然分裂。证毕。

对于 $n=0$，$H_{-1}=0$，故公式给 $H^0\cong\operatorname{Hom}(H_0,A)$，不包含额外 Ext 项。

## 55.3　回到 Bredon 上同调

**定理 55.3（余诱导系数的泛系数公式）。** 对有限无反转 $G$-复形 $X$，子群 $H\le G$ 及任意阿贝尔群 $A$，有自然短正合
$$
0\to \operatorname{Ext}_{\mathbb Z}^1(H_{n-1}(X^H;\mathbb Z),A)
\longrightarrow H_G^n(X;I_H(A))
\longrightarrow \operatorname{Hom}_{\mathbb Z}(H_n(X^H;\mathbb Z),A)\to0.
\tag{55.7}
$$
此短正合可作非自然分裂。

**证明。** 定理 54.4 将中间群自然识别为固定空间的普通上同调。其固定子复形有限，故普通单纯链复形满足定理 55.2 的自由有限生成条件。代入 (55.4) 即得 (55.7)，自然性也由定理 54.4 与泛系数序列共同保证。证毕。

特别若 $A$ 是内射群，$\operatorname{Ext}_{\mathbb Z}^1(-,A)=0$：沿 (55.6) 的子群包含，同态到 $A$ 可延拓，故余核为零。于是有自然同构
$$
H_G^n(X;I_H(A))\cong\operatorname{Hom}(H_n(X^H;\mathbb Z),A).
\tag{55.8}
$$
同理若 $H_{n-1}(X^H;\mathbb Z)$ 自由，其 Ext 项消失。对 $A=\mathbb Z$ 且固定空间同调有挠元时，通常不能只取整数同态，而必须保留 Ext 项。

这里的泛系数序列用的是整数环上的普通 Ext，并非把 $\operatorname{Ext}_{\mathcal A_G}$ 替代为每个对象的群 Ext。之所以可得到 (55.7)，关键是余诱导伴随给出的固定空间普通链模型；对于任意轨道系数系统，自然变换群还受到不同固定空间之间限制箭头的约束，该公式不能无假设推广。

## 55.4　挠元的具体读数

**命题 55.4（有限生成同调群的计算式）。** 若
$$
H_n(X^H;\mathbb Z)\cong\mathbb Z^{r_n}
\oplus\bigoplus_{i=1}^{s_n}\mathbb Z/d_{n,i}\mathbb Z,
\qquad d_{n,i}\ge2,
\tag{55.9}
$$
则作为阿贝尔群，存在同构
$$
H_G^n(X;I_H(A))\cong
A^{r_n}\oplus\bigoplus_{i=1}^{s_n}A[d_{n,i}]
\oplus\bigoplus_{j=1}^{s_{n-1}}A/d_{n-1,j}A,
\tag{55.10}
$$
其中 $A[d]=\{a\in A:da=0\}$。

**证明。** 对自由群，$\operatorname{Hom}(\mathbb Z,A)=A$ 且一阶 Ext 为零；对循环挠群，从自由分解
$$
0\to\mathbb Z\xrightarrow{d}\mathbb Z\to\mathbb Z/d\mathbb Z\to0
$$
取同态到 $A$ 得乘 $d$ 的映射，因此 $\operatorname{Hom}(\mathbb Z/d,A)=A[d]$ 且 $\operatorname{Ext}^1(\mathbb Z/d,A)=A/dA$。有限直和中的 Hom 与 Ext 可按分量计算，因为把各自由分解有限直和仍为自由分解。最后用定理 55.3 的非自然分裂得到 (55.10)。证毕。

**例 55.5（射影平面的挠元）。** 若某固定空间是实射影平面 $\mathbb RP^2$，其整数同调由标准 CW 结构得到 $C_2\xrightarrow{2}C_1\xrightarrow{0}C_0$，故 $H_0=\mathbb Z$、$H_1=\mathbb Z/2\mathbb Z$、$H_2=0$。取 $A=\mathbb Z$，式 (55.10) 给一次余诱导 Bredon 上同调为零，而二次为 $\mathbb Z/2\mathbb Z$，挠元上移一次。若改用 $A=\mathbb Z/2\mathbb Z$，一次由 $A[2]$ 得一个二阶群，二次由 $A/2A$ 也得一个二阶群。这正体现两种不同的代数来源。

## 习题

<div data-mb-exercise="ch55-ex01" data-mb-answer="ch55-ex01-answer">

**习题 55.1。** 若闭上链 $\varphi:C_n\to A$ 的限制在 $Z_n$ 上为零，证明它唯一分解为 $\alpha\partial$，且说明为什么其上同调类未必为零。

</div>

<div data-mb-exercise="ch55-ex02" data-mb-answer="ch55-ex02-answer">

**习题 55.2。** 计算 $\operatorname{Hom}(\mathbb Z/6\mathbb Z,\mathbb Z/4\mathbb Z)$ 与 $\operatorname{Ext}_{\mathbb Z}^1(\mathbb Z/6\mathbb Z,\mathbb Z/4\mathbb Z)$。

</div>

<div data-mb-exercise="ch55-ex03" data-mb-answer="ch55-ex03-answer">

**习题 55.3。** 若固定空间整数同调满足 $H_1=\mathbb Z^2\oplus\mathbb Z/3\mathbb Z$、$H_2=\mathbb Z\oplus\mathbb Z/2\mathbb Z$，取 $A=\mathbb Z$，计算二次余诱导 Bredon 上同调。

</div>

<div data-mb-exercise="ch55-ex04" data-mb-answer="ch55-ex04-answer">

**习题 55.4。** 对例 55.5 改取 $A=\mathbb Q/\mathbb Z$，计算一次和二次余诱导 Bredon 上同调。

</div>

<div data-mb-exercise="ch55-ex05" data-mb-answer="ch55-ex05-answer">

**习题 55.5。** 若 $X^H$ 为空，而其他子群的固定空间不一定为空，证明 $H_G^n(X;I_H(A))=0$ 对所有非负次数成立，并指出不能据此推出对其他系数系统也消失。

</div>

[查看本章题解](SOLUTIONS.md#第五十五章)
