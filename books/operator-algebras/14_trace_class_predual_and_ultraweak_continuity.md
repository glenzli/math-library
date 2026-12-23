# 第十四章　迹类泛函为何是弱闭代数的自然读数

一个矩阵元只询问算子怎样作用在两条向量之间；把一串矩阵元按绝对可和的权重相加，就得到迹类读数。在无限维里，这两类读数定义的拓扑不总相同，却在范数有统一界时互相兼容。本章先证明迹类空间的对偶恰好是所有有界算子，再把读数限制到弱闭代数；在这一步中，不能区分任何代数元素的那些迹类算子恰好构成需要除掉的子空间。

## 14.1 有界算子与迹类之间的配对

内积仍对第二变量线性。记 $\mathcal S_1(H)$ 为迹类空间，迹范数为 $\|s\|_1$。可把它从有限秩算子出发、按奇异值之和完备化得到；有限秩在该范数下稠密。对 $x,y\in H$，写 $R_{x,y}h=x\langle y,h\rangle$。其唯一可能非零的奇异值为 $\|x\|\|y\|$，且
$$
\|R_{x,y}\|_1=\|x\|\|y\|,\qquad
\operatorname{Tr}(TR_{x,y})=\langle y,Tx\rangle .
$$
这由在一组正交基上求和，或从 $TR_{x,y}=R_{Tx,y}$ 直接读出。配对开始在有限秩上定义：若 $s=\sum_j t_jR_{x_j,y_j}$ 是奇异值分解，$x_j,y_j$ 分别正交归一、$t_j\ge0$，则
$$
|\operatorname{Tr}(Ts)|
 \le \sum_j t_j\|T\|
 =\|T\|\|s\|_1 .
$$
故对每个有界 $T$，它唯一延拓到整个迹类；用同一记号 $\operatorname{Tr}(Ts)$ 表示延拓的配对。

**对偶识别。** $\mathcal S_1(H)^*=\mathcal B(H)$ 等距成立，对应为 $T\mapsto[s\mapsto\operatorname{Tr}(Ts)]$。

**证明。** 上式给范数不超过 $\|T\|$。给单位 $x$，只要 $Tx\ne0$ 就取 $y=Tx/\|Tx\|$；此时配对在迹范数一的 $R_{x,y}$ 上取到 $\|Tx\|$。对 $x$ 取上确界得到等距性。为证满射，取 $F\in\mathcal S_1(H)^*$。$F(R_{x,y})$ 对 $x$ 线性、对 $y$ 共轭线性，且绝对值不超过 $\|F\|\|x\|\|y\|$。Riesz 表示给唯一有界线性算子 $T$ 使 $F(R_{x,y})=\langle y,Tx\rangle$；线性和有界性分别来自 Riesz 代表的唯一性及上述界。有限秩线性展开为秩一之和，故两泛函在有限秩上一致，延拓后仍一致。

## 14.2 在有界集合上比较两种弱拓扑

**定义。** 超弱拓扑是全部读数 $T\mapsto\operatorname{Tr}(Ts)$、$s\in\mathcal S_1(H)$ 所定义的拓扑，记作 $\sigma(\mathcal B(H),\mathcal S_1(H))$。单个矩阵元是其中的秩一情形，所以超弱收敛蕴含弱算子收敛。

**有界集合上的一致性。** 若 $T_\iota\to T$ 弱算子收敛，且 $\sup_\iota\|T_\iota\|<\infty$，则 $T_\iota\to T$ 超弱收敛。因此这两种拓扑限制到任一范数有界集合时一致。

**证明。** 对固定 $s\in\mathcal S_1(H)$ 和任意 $\varepsilon>0$，取有限秩 $s_0$ 使 $\|s-s_0\|_1<\varepsilon$。分解得
$$
|\operatorname{Tr}((T_\iota-T)s)|
\le|\operatorname{Tr}((T_\iota-T)s_0)|
  +(\sup_\iota\|T_\iota\|+\|T\|)\varepsilon .
$$
第一项是有限个矩阵元，趋于零。最后令 $\varepsilon\downarrow0$。这一证明对网成立；无范数界时第二项失去控制，练习 14.5 给出反例。

## 14.3 冯·诺依曼代数的商预对偶

设 $\mathcal M\subseteq\mathcal B(H)$ 是具体冯·诺依曼代数，令
$$
\mathcal M_\perp=\{s\in\mathcal S_1(H):\operatorname{Tr}(Ts)=0\ \text{对所有 }T\in\mathcal M\},\qquad
\mathcal M_*=\mathcal S_1(H)/\mathcal M_\perp.
$$
交集中的每个等式定义一个闭子空间，所以 $\mathcal M_\perp$ 闭。$[s]$ 自然定义 $\mathcal M$ 上的泛函；下文把这类泛函称为正规泛函。

**预对偶。** $\mathcal M_*^*$ 等距等于 $\mathcal M$，配对为 $[s]\mapsto\operatorname{Tr}(Ts)$；在 $\mathcal M$ 上产生的超弱拓扑就是环境超弱拓扑的限制。

**证明。** 商空间的连续对偶等距对应于在 $\mathcal M_\perp$ 上为零的连续泛函：合成商映射得到一个方向，反过来利用商范数的下确界得到相同的范数。由 14.1 节的识别，可将它看成所有使 $\operatorname{Tr}(Ts)=0$（$s\in\mathcal M_\perp$）的有界 $T$。$\mathcal M$ 内的 $T$ 自然满足。若 $T\notin\mathcal M$，利用 $\mathcal M$ 的弱算子闭性，存在有限组矩阵元使 $T$ 的取值向量不在 $\mathcal M$ 的对应取值子空间中。该子空间是有限维线性子空间，可选线性泛函消掉它而在目标取值上不为零。因而有限个秩一读数的线性组合给某个 $s\in\mathcal M_\perp$，却有 $\operatorname{Tr}(Ts)\ne0$。这证明了所需的反向包含；最后拓扑相同，正因为 $s$ 与它的商类在 $\mathcal M$ 上给同一组读数。

例如，若 $\mathcal M=\mathcal A''$，则任一正规泛函由它在 $\mathcal A$ 上的取值决定。第十三章提供对 $\mathcal M$ 元素的统一有界强逼近，14.2 节又让这种逼近通过全部迹类读数；这就把在 $\mathcal A$ 上相等的两条读数延伸到了整个 $\mathcal M$。

## 14.4 正规读数通过有界递增极限

**递增极限的连续性。** 若 $0\le T_\iota\le CI$ 在 $\mathcal M$ 内递增，则它在 $\mathcal M$ 中有上确界 $T$，而每个正规泛函满足 $\varphi(T_\iota)\to\varphi(T)$；当 $\varphi$ 正时，数值也递增到这一极限。

**证明。** 对任意 $x$，数 $\langle x,T_\iota x\rangle$ 递增且有界。对这些极限作极化，等价于对各 $\langle y,T_\iota x\rangle$ 取极限；用统一界 $C\|x\|\|y\|$ 和 Riesz 表示得到某个 $T$。从二次型的极限看出 $0\le T_\iota\le T\le CI$，而任何上界也在二次型意义上压住 $T$。对 $B_\iota=T-T_\iota$，函数演算给 $B_\iota^2\le C B_\iota$，故 $\|B_\iota x\|^2\le C\langle x,B_\iota x\rangle\to0$。这给强收敛，强闭性使 $T\in\mathcal M$。由有界集合上的一致性，迹类读数通过极限。若泛函正，则逐项保序。

这里证明的是正规泛函的递增连续性；并未在本章把一般算子代数上满足类似性质的泛函一律化成迹类。

## 习题

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 直接计算 $R_{x,y}^*R_{x,y}$，证明 $\|R_{x,y}\|_1=\|x\|\|y\|$，并证明它给出的迹配对就是指定的矩阵元。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 在 $\ell^2(\mathbb N_+)$ 上令 $\mathcal D$ 为所有有界对角算子。证明 $\mathcal D_*$ 等距是 $\ell^1$，具体识别哪个迹类读数被商掉、哪个迹类算子能实现给定的 $\ell^1$ 列。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 在 $\ell^2(\mathbb N_+)$ 中令 $T_n=R_{e_n,e_1}$。证明 $T_n$ 超弱趋于零，却不强趋于零。请分别检验矩阵元和作用在 $e_1$ 上的向量。

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 在 $\mathcal D$ 中若有一个态 $\omega$，对每个单坐标投影 $P_j$ 都给 $\omega(P_j)=0$，证明它不能是正规态。说明只检验有限次加和为何不能发现这个问题。

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 在 $\ell^2(\mathbb N_+)$ 中取 $s=\operatorname{diag}(2^{-1},2^{-2},\ldots)$。构造正算子的网 $A_E\to0$ 强收敛，但 $\operatorname{Tr}(A_Es)=1$，从而验证有界假设不能从 14.2 节删掉。

</div>

[本章习题解答](SOLUTIONS.md#第十四章)
