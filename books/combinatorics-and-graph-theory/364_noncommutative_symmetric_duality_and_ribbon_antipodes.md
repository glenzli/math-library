# 第三百六十四章　非交换对称函数、带状基与对极公式：怎样用分次对偶把合成数切分换成连接？

上一章的拟对称函数空间是连通分次 Hopf 代数，并且每个齐次分量都是有限维的。因此可以逐次数取线性对偶，将余乘法的连续切分变为对偶空间的连字乘法，再将准交错乘法变为对偶余乘法。所得非交换对称函数具有十分简单的自由代数表示；通过基本函数的对偶带状基，可以导出二项式般简洁的乘法公式，以及 QSym 对极对合成数和下降集合的闭式表达。

## 364.1 按次数取对偶

令 $A=\mathrm{QSym}$，每一齐次分量 $A_n$ 有限维。定义它的分次对偶
$$
 \mathrm{NSym}=A^\vee=\bigoplus_{n\ge0}\operatorname{Hom}_{\mathbb Q}(A_n,\mathbb Q).
$$
记 $H_\alpha$ 为对单项式基 $M_\beta$ 的对偶基，即
$$
 \langle H_\alpha,M_\beta\rangle=\delta_{\alpha\beta}.
 \tag{364.1}
$$
不同次数空间的配对取零。由分次性与各分量有限维，可以通过有限线性计算定义对偶乘积与余乘法：
$$
 \langle ab,f\rangle=\langle a\otimes b,\Delta f\rangle,
 \qquad
 \langle\Delta a,f\otimes g\rangle=\langle a,fg\rangle.
 \tag{364.2}
$$
这里双线性配对在张量上逐因子相乘。把上一章的双代数恒等式逐项与配对比较可知：对偶乘法结合性来自原余乘法的余结合性，对偶余乘法的余结合性来自原乘法的结合性，二者的相容性同理由原相容性转置得到。对偶单位取原余单位，而对偶余单位取对原单位的评价。由于仍是连通分次双代数，上一章的几何级数构造也给出对偶 Hopf 结构；其对极恰是原对极的线性对偶：
$$
 \langle\mathcal S_{\mathrm{NSym}} a,f\rangle
 =\langle a,\mathcal S_{\mathrm{QSym}} f\rangle.
 \tag{364.3}
$$
例如这一点可以直接由原对极的两个卷积逆恒等式转置得到，对偶对极唯一性随即给该式。

## 364.2 自由非交换生成元

记合成数连接为 $\alpha\cdot\beta$（将两个部分序列顺次拼在一起）。由 QSym 的连续切分余乘法和式 (364.2)，
$$
 H_\alpha H_\beta=H_{\alpha\cdot\beta}.
 \tag{364.4}
$$
因为在 $\Delta M_\gamma$ 的切分列表中，初始段恰为 $\alpha$、后段恰为 $\beta$ 的项当且仅当 $\gamma=\alpha\cdot\beta$，出现时系数一。令 $H_i=H_{(i)}$（$i\ge1$），$H_0=1$。则 $H_\alpha=H_{a_1}\cdots H_{a_r}$，且所有合成数对应基元素线性无关。因此 NSym 是由 $H_1,H_2,\ldots$ 自由生成的非交换代数，每个 $H_i$ 的次数为 $i$。

其生成元的余乘法为
$$
 \Delta H_n=\sum_{i=0}^nH_i\otimes H_{n-i}.
 \tag{364.5}
$$
为证明，只需将其与 $M_\alpha\otimes M_\beta$ 配对。准交错乘积中出现单部分合成数 $(n)$ 的方式，或者一因子为空、另一因子为 $(n)$，或者两因子均为单部分 $(i),(n-i)$ 并一次合并成为 $(n)$。任意其他合成数因子含两个以上部分，在准交错中不可能合并自身内部的不同部分成为同一部分（原编号严格递增）。所以所有非零配对值精确对应式 (364.5)，每个值均为一。对一般的 $H_\alpha$，用 $\Delta$ 的乘法性即可从生成元公式计算。

例如
$$
 \Delta H_1=H_1\otimes1+1\otimes H_1,
 \qquad \Delta H_2=H_2\otimes1+H_1\otimes H_1+1\otimes H_2.
$$
虽然 $H_1H_2$ 不等于 $H_2H_1$，但余乘法在生成元上满足交换张量因子不变，且张量交换本身是代数同态，故 NSym 为余交换但非交换的 Hopf 代数。这与 QSym 的交换乘法、不一定余交换的余乘法相对偶。

## 364.3 基本函数的对偶：带状基

对合成数 $\alpha\models n$，令 $S(\alpha)$ 为其分隔位置集。称 $\beta$ 为 $\alpha$ 的粗化，如果 $S(\beta)\subseteq S(\alpha)$，即通过若干次合并相邻部分得到 $\beta$。定义带状基（ribbon basis）
$$
 R_\alpha=\sum_{\beta\text{ 为 }\alpha\text{ 的粗化}}
 (-1)^{\ell(\alpha)-\ell(\beta)}H_\beta.
 \tag{364.6}
$$

**命题。** 带状基与 QSym 的基本函数互为对偶，即
$$
 \langle R_\alpha,F_{n,S(\gamma)}\rangle=\delta_{\alpha\gamma}.
 \tag{364.7}
$$

**证明。** 由式 (361.3)，$F_{n,S(\gamma)}$ 是全部分隔集合包含 $S(\gamma)$ 的单项式基元素之和。与式 (364.6) 配对，结果为
$$
 \sum_{S(\gamma)\subseteq T\subseteq S(\alpha)}
       (-1)^{|S(\alpha)|-|T|}.
$$
若 $S(\gamma)$ 不包含于 $S(\alpha)$，和为空；若包含，则由二项式定理，只有两集合相等时和为一，否则为零。因此得到对偶关系。证毕。

记 $\alpha\mathbin{\odot}\beta$ 为**近连接**：先将两个非空合成数顺序连接，再合并连接处的两个相邻部分。例如
$(2,1)\cdot(3,2)=(2,1,3,2)$，
而 $(2,1)\mathbin{\odot}(3,2)=(2,4,2)$。

**定理（带状基乘法）。** 对任意非空合成数 $\alpha,\beta$，
$$
 R_\alpha R_\beta=R_{\alpha\cdot\beta}
                     +R_{\alpha\mathbin{\odot}\beta}.
 \tag{364.8}
$$

**证明。** 设 $n=|\alpha|,m=|\beta|$，取任意 $\gamma\models n+m$。由式 (364.2) 和 (363.4)，与 $F_{n+m,S(\gamma)}$ 配对时，只有切分位置 $i=n$ 的项有可能在两个张量因子上同时具有正确次数。由式 (364.7)，非零条件是分别在切点前后所保留的分隔集合恰为 $S(\alpha)$、$S(\beta)$。至于切点 $n$ 是否原本在 $S(\gamma)$ 中，不影响切分后两个内部集合。因此恰有两种可能：该切点存在，应为连接 $\alpha\cdot\beta$；该切点不存在，应为近连接 $\alpha\mathbin{\odot}\beta$。两种的配对值均为一，其余为零。因带状基与基本基对偶，所以得到所需乘法式。证毕。

例如 $R_{(2)}R_{(1)}=R_{(2,1)}+R_{(3)}$，而 $R_{(1)}R_{(2)}=R_{(1,2)}+R_{(3)}$，因此带状基乘法虽然很简单，却不能忽略部分顺序。

## 364.4 非交换生成元与单项式对极闭式

考虑非交换系数的形式生成函数 $H(z)=\sum_{n\ge0}H_n z^n$（$z$ 作为中心变量）。式 (364.5) 意味着它是群型级数（group-like）：在张量积中 $\Delta H(z)=H(z)\otimes H(z)$，这里右式按同一个形式变量相乘、逐次数理解。由对极恒等式，
$$
 \mathcal S(H(z))H(z)=1=H(z)\mathcal S(H(z)).
$$
$H(z)$ 常数项为一，因此该形式逆就是几何级数
$$
 H(z)^{-1}=\sum_{k\ge0}(-1)^k\left(\sum_{n\ge1}H_nz^n\right)^k.
$$
在 $z^n$ 的系数中，$k$ 个正次数因子的次数和恰为 $n$，故
$$
 \mathcal S_{\mathrm{NSym}}(H_n)
   =\sum_{\alpha\models n}(-1)^{\ell(\alpha)}H_\alpha
 \qquad(n\ge1).
 \tag{364.9}
$$

使用对极反乘法性 $\mathcal S(ab)=\mathcal S(b)\mathcal S(a)$。为说明此性质从哪里来，在双变量线性映射上取卷积，函数 $(a,b)\mapsto ab$ 有卷积逆 $(a,b)\mapsto\mathcal S(ab)$（余乘法与乘法相容）；它也有另一个候选卷积逆 $(a,b)\mapsto\mathcal S(b)\mathcal S(a)$。例如一个方向的乘积为
$\sum a_1b_1\mathcal S(b_2)\mathcal S(a_2)=\epsilon(b)\sum a_1\mathcal S(a_2)=\epsilon(a)\epsilon(b)1$，反方向同理，其中下标1、2表示余乘积的两因子。逆元唯一，故反乘法性成立。

由式 (364.4)、(364.9)，对一个合成数 $\beta=(b_1,\ldots,b_k)$，
$$
 \mathcal S_{\mathrm{NSym}}(H_\beta)
 =\mathcal S(H_{b_k})\cdots\mathcal S(H_{b_1}).
$$
展开后，每项合成数 $\alpha$ 是将反转序列 $\operatorname{rev}(\beta)=(b_k,\ldots,b_1)$ 的各部分独立细分所得；固定细分有唯一方式，符号为 $(-1)^{\ell(\alpha)}$。因此
$$
 \mathcal S_{\mathrm{NSym}}(H_\beta)=
 \sum_{\alpha\text{ 细化 }\operatorname{rev}(\beta)}
             (-1)^{\ell(\alpha)}H_\alpha.
 \tag{364.10}
$$
再利用式 (364.3) 的对偶关系，得到：

**定理（单项式基的对极）。**
$$
 \mathcal S_{\mathrm{QSym}}(M_\alpha)
 =(-1)^{\ell(\alpha)}
   \sum_{\beta\text{ 粗化 }\operatorname{rev}(\alpha)}M_\beta.
 \tag{364.11}
$$
事实上某个 $M_\beta$ 的系数正是 $\langle\mathcal S(H_\beta),M_\alpha\rangle$，由式 (364.10) 非零当且仅当 $\alpha$ 细化 $\operatorname{rev}(\beta)$，即 $\beta$ 粗化 $\operatorname{rev}(\alpha)$，并具有所列符号。空合成数的对极为自身。

例如 $\mathcal S(M_{(2,1)})=M_{(1,2)}+M_{(3)}$，与上一章递推相符。此处反转部分顺序是重要的，不能只用粗化而不反转。

## 364.5 基本函数对极的下降集合公式

对 $S\subseteq[n-1]$（$n\ge1$），记 $S^\mathrm r=\{n-i:i\in S\}$。反转合成数恰将分隔集合变为 $S^\mathrm r$。由式 (361.3) 和 (364.11)，
$$
 \mathcal S(F_{n,S})=
 \sum_{T\supseteq S}(-1)^{|T|+1}\sum_{U\subseteq T^\mathrm r}M_U.
$$
对固定 $U\subseteq[n-1]$，其系数为
$$
 \sum_{T\supseteq S\cup U^\mathrm r}(-1)^{|T|+1}.
$$
由布尔格上的交替和，该系数在 $S\cup U^\mathrm r=[n-1]$ 时为 $(-1)^n$，否则为零。非零条件等价于 $U\supseteq[n-1]\setminus S^\mathrm r$。所以
$$
 \boxed{\mathcal S(F_{n,S})=(-1)^n F_{n,[n-1]\setminus S^\mathrm r}.}
 \tag{364.12}
$$
这表明基本函数的对极只需先反射下降位置再取补集，并给整体次数奇偶符号。这样的组合描述在单项式基中并不显然，正是分次对偶、自由生成元和基本基变换共同给出的简化。

## 习题

<div data-mb-exercise="ch364-ex01">

由生成元余乘法公式求 $\Delta(H_1H_2)$，并核对它与 $\Delta(H_2H_1)$ 的区别。使用式 (364.4) 解释为何交换乘法因子一般改变结果。

</div>

<div data-mb-exercise="ch364-ex02">

写出 $R_{(2,1)}$、$R_{(1,2)}$ 的 $H$ 基展开，验证它们与 $F_{3,\{2\}}$、$F_{3,\{1\}}$ 的对偶关系。求 $R_{(2)}R_{(1)}$ 及 $R_{(1)}R_{(2)}$ 的带状基展开。

</div>

<div data-mb-exercise="ch364-ex03">

利用式 (364.9) 求 $\mathcal S_{\mathrm{NSym}}(H_3)$，再利用对极反乘法性求 $\mathcal S_{\mathrm{NSym}}(H_2H_1)$ 的 $H$ 基展开。

</div>

<div data-mb-exercise="ch364-ex04">

使用单项式对极闭式求 $\mathcal S(M_{(3,1,2)})$。再求 $\mathcal S(F_{4,\{1\}})$，分别解释反转、粗化与下降集合反射补集在计算中的作用。

</div>

<div data-mb-exercise="ch364-ex05">

由式 (364.12) 证明对任意基本函数 $\mathcal S^2(F_{n,S})=F_{n,S}$，故 QSym 的对极是对合。然后分别计算 $\mathcal S(h_n)$ 与 $\mathcal S(e_n)$，其中 $h_n=F_{n,\varnothing}$、$e_n=F_{n,[n-1]}$。

</div>
