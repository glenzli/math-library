# 第六十四章　Borel 同伦商的 bar 链模型与 Shapiro 同构

第五章从齐次 bar 单纯集建立了自由可缩空间和同伦商，第三十六章至第六十三章则主要发展固定空间及轨道范畴的 Bredon 理论。回到 Borel 同伦商时，适宜的计算对象并不是轨道范畴的所有固定空间链，而是带群作用的普通空间链与群环上的自由分解。本章先从齐次 bar 的几何胞腔构造群环自由链分解，核对右模与左对角作用的逆元约定，再把 Borel 同伦商的胞腔链识别成一个双链复形；最后从这个自由分解证明 Shapiro 同构，为下一章按胞腔稳定子和按空间同调两种计算准备。

## 64.1　归一化齐次 bar 右模分解

沿用第五章的齐次 bar 模型 $EG$，非退化的 $n$ 单纯形标记为 $(g_0,\ldots,g_n)$，要求相邻元素不同。其胞腔整数链 $P_n$ 由这些元组自由生成；含相邻重复标签的元组按零处理，边界为
$$
\partial(g_0,\ldots,g_n)=
\sum_{i=0}^n(-1)^i(g_0,\ldots,\widehat g_i,\ldots,g_n).
\tag{64.1}
$$
在次数零加增广 $\epsilon:P_0\to\mathbb Z$，把任意单标签生成元送到一。$EG$ 上原左乘作用转化成右群环模作用
$$
(g_0,\ldots,g_n)\cdot h=(h^{-1}g_0,\ldots,h^{-1}g_n).
\tag{64.2}
$$
这样在代数平衡张量中，右作用的逆元恰与空间上的左对角作用相匹配。

**定理 64.1（bar 自由分解）。** $P_*\to\mathbb Z$ 是平凡右 $\mathbb ZG$ 模的自由分解；每个 $P_n$ 以首标签为单位元的非退化元组为右群环模基。

**证明。** 根据 (64.2)，任一元组可唯一写成首标签为单位元的元组右乘某个群元：归一化为 $(1,g_0^{-1}g_1,\ldots,g_0^{-1}g_n)$，再右乘 $g_0^{-1}$。群作用不改变相邻重复关系，因此这给群环自由基。边界与右乘交换，增广给平凡模上的同态。
作为增广阿贝尔链复形，定义额外首标签算子
$$
s(g_0,\ldots,g_n)=(1,g_0,\ldots,g_n),\qquad s(1_{\mathbb Z})=(1).
$$
插入首标签若产生相邻重复就记零；原有相邻重复的元组插入后仍重复，故算子可下降到归一化链。边界删除新首标签给原元组，其余删除项各自与 $s\partial$ 反号，得到
$$
\partial s+s\partial=\operatorname{id}.
\tag{64.3}
$$
在增广次也成立，因 $\epsilon(1)=1$。所以增广链正合。这一收缩本身通常不右等变，但正合性只需核等于像作为阿贝尔群成立；边界与增广已是右模同态，核和像自动是子模，故也是右群环模的正合分解。证毕。

对左 $\mathbb ZG$ 模 $V$，定义
$$
H_n(G;V)=H_n(P_*\otimes_{\mathbb ZG}V).
\tag{64.4}
$$
自由分解比较定理（定理 52.2 的模范畴版本）说明此计算与所选自由分解无关。

## 64.2　非齐次边界与逆元约定

对于首标签归一为一的元组，令
$$
h_i=g_{i-1}^{-1}g_i,\qquad
[h_1|\cdots|h_n]=(1,h_1,h_1h_2,\ldots,h_1\cdots h_n).
$$

**命题 64.2（带系数的非齐次 bar 边界）。** 在 (64.2) 的右作用约定下，
$$
\begin{aligned}
\partial([h_1|\cdots|h_n]\otimes v)
={}&[h_2|\cdots|h_n]\otimes h_1^{-1}v\\
&+\sum_{i=1}^{n-1}(-1)^i
[h_1|\cdots|h_i h_{i+1}|\cdots|h_n]\otimes v\\
&+(-1)^n[h_1|\cdots|h_{n-1}]\otimes v.
\end{aligned}
\tag{64.5}
$$
含单位元的差分元组按零处理。

**证明。** 删除首标签时，剩余元组首标签为 $h_1$；归一化到首标签一后，原剩余元组等于归一化元组右乘 $h_1^{-1}$。在平衡张量中把该右乘送到系数 $v$ 上，就得到 $h_1^{-1}v$，故逆元不能略去。删除内部标签把相邻两个差分合并为 $h_i h_{i+1}$；删除末标签则去掉末差分。各项的符号来自 (64.1)，退化项为零，所以 (64.5) 成立。证毕。

**例 64.3（二阶群的符号系数）。** 若 $G=C_2=\{1,t\}$，并令 $V=\mathbb Z$ 取 $t$ 作用为负号，那么每个次数一个 bar 基元，内部项都退化，边界为 $(-1+(-1)^n)$ 乘前一基元。因此正奇次边界为乘 $-2$，正偶次边界为零，得到 $H_0(G;V)=\mathbb Z/2$、正偶次 $\mathbb Z/2$、正奇次零。与第五章平凡系数中正奇次为 $\mathbb Z/2$ 的结果不同。

## 64.3　Borel 同伦商的双链模型

设 $X$ 为有限 $G$-CW 复形，每个胞腔轨道形如 $G/H\times D^q$，群不作用于圆盘坐标。这包含无反转的有限 $G$-单纯复形。其普通整数胞腔链 $C_q(X)$ 为左 $\mathbb ZG$ 模，边界等变。Borel 同伦商取 $(EG\times X)/G$ 的左对角商。

**定理 64.4（Borel 胞腔双链模型）。** 有自然于等变胞腔映射的链识别
$$
C_n^{\rm cell}(X_{hG};\mathbb Z)
\cong\bigoplus_{p+q=n}P_p\otimes_{\mathbb ZG}C_q(X),
\tag{64.6}
$$
其总边界为
$$
\partial(e\otimes c)=\partial_Pe\otimes c+(-1)^p e\otimes\partial_Xc
\quad(e\in P_p,\ c\in C_q(X)).
\tag{64.7}
$$

**证明。** 使用 CW 乘积的标准胞腔构造：当一因子为有限 CW 复形时，两个 CW 复形的普通乘积具有以开胞腔乘积为开胞腔的 CW 结构；乘积定向按第一因子的定向在前、第二因子在后。这里 $X$ 有限，故该定理适用；其胞腔边界由标准圆盘乘积的定向边界计算给
$$
\partial(a\times b)=(\partial a)\times b+(-1)^{\dim a}a\times(\partial b).
$$
群作用把每个乘积胞腔送到另一乘积胞腔，而且 $EG$ 上非退化元组胞腔的标签被群自由置换，所以任何乘积开胞腔的稳定子都为平凡。于是轨道商具有每个乘积胞腔轨道对应一个胞腔的 CW 结构：其特征映射由原乘积特征映射后复合商映射给出，同一轨道可选任一代表；开胞腔内部不被进一步识别，边界附着沿较低骨架，由共同商拓扑得到 CW 弱拓扑。其边界正是乘积边界模群识别。
定向方面，$EG$ 的标签左乘保持单纯形坐标定向，$X$ 上每个胞腔轨道选圆盘定向后由群作用复制，故乘积胞腔轨道对应的链生成元正是 $(e,c)$ 的轨道。根据右模约定 (64.2)，识别 $(g^{-1}e,c)$ 与 $(e,gc)$ 等价于左对角作用识别；代数链上就是 $e\cdot g\otimes c=e\otimes gc$。因此得到 (64.6)，而乘积边界符号给 (64.7)。胞腔链比较计算普通同调，所以该总链复形确实计算 $H_*(X_{hG};\mathbb Z)$。证毕。

当系数换为一个交换环 $R$，可将相应自由链与 $R$ 张量，或直接用 $R$ 上的胞腔链与 $RG$ 模定义类似模型。下文主要书写整数系数。

## 64.4　轨道胞腔与 Shapiro 同构

对 $H\le G$ 以及左 $\mathbb ZH$ 模 $V$，记诱导群环模
$$
\operatorname{Ind}_H^G V=\mathbb ZG\otimes_{\mathbb ZH}V.
$$
当 $V=\mathbb Z$ 为平凡模时，该模自然是自由整数格 $\mathbb Z[G/H]$，基由左陪集组成。

**定理 64.5（群同调的 Shapiro 同构）。**
$$
H_p(G;\operatorname{Ind}_H^G V)\cong H_p(H;V)
\tag{64.8}
$$
自然成立。

**证明。** 将 $P_*$ 的右群环模结构限制到 $H$。自由 $\mathbb ZG$ 模在限制后仍为自由 $\mathbb ZH$ 模，因为 $\mathbb ZG$ 作为右 $\mathbb ZH$ 模可用左陪集代表分解为若干自由模直和；增广正合性不受限制改变。所以限制后的 $P_*\to\mathbb Z$ 是平凡右 $\mathbb ZH$ 模的自由分解。
平衡张量有逐次同构
$$
P_p\otimes_{\mathbb ZG}(\mathbb ZG\otimes_{\mathbb ZH}V)
\cong P_p|_H\otimes_{\mathbb ZH}V,\qquad
e\otimes(g\otimes v)\mapsto eg\otimes v.
$$
这里 $eg$ 是右模乘法，逆为 $e\otimes v\mapsto e\otimes(1\otimes v)$；基本平衡关系保证两者良定义且互逆。它们与 $P_*$ 的边界交换。右侧按群同调定义和分解无关性计算 $H_p(H;V)$，故得结论。证毕。

特别地，单条轨道 $G/H$ 的胞腔链只在零次有 $\mathbb Z[G/H]$，由定理 64.4 和 64.5，$H_*( (G/H)_{hG})\cong H_*(H;\mathbb Z)$，与第五章的空间论证一致。下一章将这条同构应用到每个轨道胞腔上。

## 习题

<div data-mb-exercise="ch64-ex01" data-mb-answer="ch64-ex01-answer">

**习题 64.1。** 若 $G$ 阶为 $m$，证明 $P_n$ 作为自由右 $\mathbb ZG$ 模的秩为 $(m-1)^n$。

</div>

<div data-mb-exercise="ch64-ex02" data-mb-answer="ch64-ex02-answer">

**习题 64.2。** 直接由 (64.5) 写出一、二次非齐次边界，并验证二次边界再取边界为零（允许群元素不交换）。

</div>

<div data-mb-exercise="ch64-ex03" data-mb-answer="ch64-ex03-answer">

**习题 64.3。** 对 $C_2$ 的平凡左模 $\mathbb Z$，计算 bar 链的奇偶边界；再与符号模比较。

</div>

<div data-mb-exercise="ch64-ex04" data-mb-answer="ch64-ex04-answer">

**习题 64.4。** 对 $X=G/H$ 的一个轨道，写出 (64.6) 的总链复形各次群，并说明为什么只有 $q=0$ 一列。

</div>

<div data-mb-exercise="ch64-ex05" data-mb-answer="ch64-ex05-answer">

**习题 64.5。** 在 (64.7) 中逐项核对总边界平方等于零，并说明若删去 $(-1)^p$，为什么一般不会得到链复形。

</div>

[查看本章题解](SOLUTIONS.md#第六十四章)
