# 第一章　一个词是从左边还是右边寻找搭配

英文片段 every bird 还不能独立断言一件事，却能和动词片段相接而构成句子。动词 sees 又需要一个右边的宾语，才得到一个等待左边主语的片段。如果只记搭配需要多少个词，就会漏掉这些方向限制。本章把等待的对象和等待方向一道写成类型，建立一个足够小、可以逐步核对的范畴语法，并检验一个代数条件能否完全代替句法分析。

## 1.1 两种斜线给出两种搭配方式

从原子类型 $\mathsf N$（名词类）、$\mathsf{NP}$（名词短语）、$\mathsf S$（句子）出发，递归构造类型 $A/B$ 与 $B\backslash A$。斜线类型代表一种尚未完成的搭配：前者在右边等待 $B$，后者在左边等待 $B$。只允许对相邻成分使用以下两种应用：
$$
 \frac{A/B\qquad B}{A},\qquad
 \frac{B\qquad B\backslash A}{A}.
$$
这里的等型是形式表达式的相等，不允许自行交换两个类型，也不许借用其他逻辑规则。

给每个词项指定有限个可选类型。一段词序 $(w_1,\ldots,w_n)$ 的应用树，是一棵有序二叉树：叶从左到右为这些词项，选择它们的词典类型；每个内部节点按上述一种应用归约。若根类型为 $\mathsf S$，就说这段词序在这个模型中是一个句子。树的不同括法、词典类型选择或应用规则均区分为不同的分析。本册只谈这个有限词典中的应用式片段。

例如给 every 和 some 都赋予 $\mathsf{NP}/\mathsf N$，bird 与 fish 赋予 $\mathsf N$，sees 赋予 $(\mathsf{NP}\backslash\mathsf S)/\mathsf{NP}$。片段 every bird 和 some fish 先分别归约得到 $\mathsf{NP}$。动词与右侧 $\mathsf{NP}$ 归约得到 $\mathsf{NP}\backslash\mathsf S$，再与左侧 $\mathsf{NP}$ 相接，得到 $\mathsf S$。词义的计算将留给第二章。在这个很小的词典里，词项的可用类型本来就是假设，不代表对其它自然语言或其它语境的判断。

<a id="directional-language-residuals"></a>

## 1.2 斜线不是除号，而是两个不同的余量

取一个有限字母表 $\Sigma$，记 $\Sigma^*$ 为其所有有限字串（含空字）。语言是 $\Sigma^*$ 的子集，语言的乘积 $XY=\{xy:x\in X,\ y\in Y\}$ 使用从左到右的拼接。对两个语言 $A,B$ 定义
$$
 A/B=\{u:\text{对每个 }v\in B,\ uv\in A\},\qquad
 B\backslash A=\{u:\text{对每个 }v\in B,\ vu\in A\}.
$$
字串的拼接通常不交换，因此这两个集合通常不同。

**命题 1.1（左、右残余）。** 对任意语言 $A,B,X$，有
$$
 X B\subseteq A\quad\Longleftrightarrow\quad X\subseteq A/B,\qquad
 B X\subseteq A\quad\Longleftrightarrow\quad X\subseteq B\backslash A.
$$
将原子类型解释为任意语言，再以这两个残余解释斜线。那么任意应用树中，只要所有叶的词串分别属于其指定语言，整个树的产出就属于根类型对应的语言。

**证明。** 第一个左侧条件说任取 $u\in X$ 与 $v\in B$ 都有 $uv\in A$，恰说每个 $u\in X$ 属于右残余 $A/B$。第二个等价交换拼接方向，论证相同。特别地 $(A/B)B\subseteq A$、$B(B\backslash A)\subseteq A$。对应用树逐层归纳，叶的语义归属已知；内部每个节点由这两个包含式之一把相邻两段的产出合成所需类型。$\square$

因此左右应用有一个严格的非交换语言语义。此命题只断言解析成功的树满足所给集合解释，不说任意这样的成员关系都能反推出某一棵词典应用树。

<a id="free-group-type-necessary-invariant"></a>

## 1.3 代数上能相消，并不能保证句法上能相接

取由各原子类型生成的自由群 $F$，其元素可用字母及逆元组成的约化字表示。对类型定义群值：
$$
 g(P)=P\quad(P\text{ 为原子}),\qquad
 g(A/B)=g(A)g(B)^{-1},\qquad
 g(B\backslash A)=g(B)^{-1}g(A).
$$

**定理 1.2（自由群必要不变量）。** 若一列已选词典类型 $T_1,\ldots,T_n$ 能由应用树归约成类型 $T$，则 $g(T_1)\cdots g(T_n)=g(T)$。反向命题一般不成立。

**证明。** 对向右等待的应用，$g(A/B)g(B)=g(A)$；对向左等待的应用，$g(B)g(B\backslash A)=g(A)$。树中每次应用均以一个群值代替两个原有相邻群值而保留乘积。沿树归约直到根，得到必要等式。反之，类型列 $(\mathsf N/\mathsf N,\mathsf S)$ 的群值依次为 $1,\mathsf S$，其乘积恰为 $\mathsf S$。但第一个类型等待的是 $\mathsf N$ 而不是 $\mathsf S$，第二个也不是向左等待的斜线类型。唯一的二叶二叉树无法应用任何规则，所以不存在归约。$\square$

为避免把这个不变量再削弱，可以比较 $\mathsf{NP},\mathsf{NP}\backslash\mathsf S$ 与其反序。前者可以直接归约，群值乘积为 $\mathsf S$；后者的乘积 $\mathsf{NP}^{-1}\mathsf S\mathsf{NP}$ 是另一个自由群元素。但若只记每种原子的正负出现总次数，二者的数值相同。在依赖词序的系统中，还需要保留非交换顺序。

<a id="directional-chart-counting"></a>

## 1.4 直接算有多少棵应用树

为找到真正的解析树，而不是停在必要不变量上，令 $\mathcal T$ 为给定词典类型及目标类型的全部子表达式所成的有限集合。每次应用的结果都是某个输入斜线类型的子表达式，所以所有可达类型都在 $\mathcal T$ 内。用半开区间 $[i,j)$ 表示第 $i$ 个到第 $j-1$ 个词项，编号从 $0$ 起。令 $M_T(i,j)$ 为该词段恰有多少棵根类型为 $T$ 的应用树。

**定理 1.3（保词序的计数区间表）。** 长度为一时，若词典允许该词的类型 $T$，则 $M_T(i,i+1)=1$，否则为零。这里词典按不同类型的集合计，不把相同类型的两种语义重复计算。长度大于一时，
$$
\begin{aligned}
 M_T(i,j)
 &=\sum_{i<k<j}\sum_{\substack{B\in\mathcal T\\T/B\in\mathcal T}}
          M_{T/B}(i,k)M_B(k,j)\\
 &\quad+\sum_{i<k<j}\sum_{\substack{B\in\mathcal T\\ B\backslash T\in\mathcal T}}
          M_B(i,k)M_{B\backslash T}(k,j).
\end{aligned}
$$
按区间长度递增填表，就得到全部计数。若一次整数加法或乘法计作一个操作，使用预先枚举的类型对子，时间上界为 $O(n^3|\mathcal T|^2)$，表的整数格数为 $O(n^2|\mathcal T|)$。

**证明。** 一棵含至少两个叶的应用树的根，必把产出从某个唯一的词间位置 $k$ 分成两个非空连续段。根应用或者是向右等待式，或者是向左等待式，因而它的两个子树类型必属于公式中某一匹配对子。固定根的切分、类型及应用规则后，左右子树可独立选择，故数目相乘。不同的根描述或子树选择产生不同的树，因而可以直接相加。按长度归纳，从单词的初始格得到所有计数。所有根对子至多 $|\mathcal T|^2$ 种，每种对子预先判断是否可应用并确定结果类型；全体区间的切分总数为 $O(n^3)$。于是计数时间和表的形状如上。该复杂度不计大整数的位数增长。$\square$

**例 1.4。** 取人为句段 all birds outside，依次指定类型 $\mathsf{NP}/\mathsf{NP},\mathsf{NP},\mathsf{NP}\backslash\mathsf{NP}$。可以先将左两词相接再与第三词相接；也可以先将后两词相接再让第一词作用于其结果。两棵树的根都是 $\mathsf{NP}$，最后语义是否相同，则要检查两种修饰操作的组合关系。

## 习题

<div data-mb-exercise="cts-01-transitive">

**1.1。** 在第一节词典中给 small 指定 $\mathsf N/\mathsf N$。对 every small bird sees some fish 写出一棵根为 $\mathsf S$ 的完整应用树，应标出每一步的类型。

</div>

<div data-mb-exercise="cts-01-reverse-order">

**1.2。** 取两词片段 birds fly，分别指定类型 $\mathsf{NP}$ 和 $\mathsf{NP}\backslash\mathsf S$。求它的根类型，并用自由群不变量说明反序 fly birds 为什么在同一词典中不能归约为 $\mathsf S$。

</div>

<div data-mb-exercise="cts-01-language-residual">

**1.3。** 在字母表 $\{a,b\}$ 上，令 $A=\{ab\}$、$B=\{b\}$，求 $A/B$ 与 $B\backslash A$。分别检查命题 1.1 的两个方向及相应的应用包含式。

</div>

<div data-mb-exercise="cts-01-group-false-positive">

**1.4。** 解释 $(\mathsf N/\mathsf N,\mathsf S)$ 为什么通过自由群测试却不能归约。再举出一组类型列只能通过各原子净次数的交换测试、却不能通过自由群测试的例子。

</div>

<div data-mb-exercise="cts-01-two-trees">

**1.5。** 对例 1.4 的三个词项，用定理 1.3 填出两个长度为二的 $\mathsf{NP}$ 格及整个长度为三的 $\mathsf{NP}$ 格。证明根类型 $\mathsf{NP}$ 恰有两棵树，不存在第三棵。

</div>
