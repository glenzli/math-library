# 第四十四章　不用预先知道哪一层，怎样从一个二元运算复原半格和

上一章把纤维和转运都作为输入，再算出一个较大的代数。现在把问题倒过来：若我们只拿到这个大代数，怎样判断哪些元素原来在同一层？理想的探针是一个特殊的二元运算：输入第一个元素和一个用于指定层的第二元素，把第一元素送往两层的并，但不应让第二元素的内部数值参与计算。本章用五组等式描述这种探针，逐步从它恢复同层关系、并半格及所有转运，并严格说明五组条件各自承担了什么。

前置：[Płonka 和与正则恒等式](43_plonka_sums_and_regular_term_identities.md)。仍采用无零元运算的同一签名 $\Sigma$。

## 44.1 从内部探针得到一个并半格

给定非空代数 $A$。在其底集合上另给一个二元运算 $a\cdot b$，它可以是原代数的某个项运算，也可以作为额外提供的数据。称其为划分函数，若对全部元素及每个 $r$ 元原签名符号 $f$（$r\ge1$）有
$$
\begin{aligned}
\mathrm{P1}:&\quad a\cdot a=a,\\
\mathrm{P2}:&\quad (a\cdot b)\cdot c=a\cdot(b\cdot c),\\
\mathrm{P3}:&\quad a\cdot(b\cdot c)=a\cdot(c\cdot b),\\
\mathrm{P4}:&\quad f(a_1,\ldots,a_r)\cdot b
              =f(a_1\cdot b,\ldots,a_r\cdot b),\\
\mathrm{P5}:&\quad b\cdot f(a_1,\ldots,a_r)=b\cdot a_1\cdots a_r .
\end{aligned}
$$
右侧多项乘积由 P2 可任意结合。P3 只让第一因子之后的因子交换，并没有交换第一因子和第二因子；保留这个首槽是探针能够记住被转运元素的原因。

**命题 44.1（纤维关系与指标）。** 定义
$$
a\sim b \quad\Longleftrightarrow\quad a\cdot b=a\text{ 且 } b\cdot a=b .
$$
仅由 P1–P3，此关系是等价关系，且对 $\cdot$ 为同余；商集 $I=A/{\sim}$ 带并半格结构
$$
[a]\vee[b]=[a\cdot b].
$$

**证明。** 自反与对称直接；若 $a\sim b\sim c$，则 $a\cdot c=(a\cdot b)\cdot c=a\cdot(b\cdot c)=a\cdot b=a$，交换首尾同理给 $c\cdot a=c$，故传递。借 P2，P3 可在乘积中交换任何相邻非首因子，把这一计算继续用于商的良定义性。若 $a\sim a',b\sim b'$，则
$$
(a\cdot b)\cdot(a'\cdot b')=
a\cdot a'\cdot b\cdot b'=a\cdot b.
$$
反向乘积同样为 $a'\cdot b'$，所以两结果等价。商上结合与幂等继承 P2、P1。又有 $(a\cdot b)\cdot(b\cdot a)=a\cdot a\cdot b\cdot b=a\cdot b$，反向乘积为 $b\cdot a$，故 $a\cdot b\sim b\cdot a$。商的并于是交换，成为并半格。$\square$

## 44.2 原运算如何落在纤维里

**引理 44.2。** 除 P1–P3 外再使用 P4、P5，则每个等价类 $A_i$ 对原签名运算封闭。更一般地，对任意 $a_\ell\in A_{i_\ell}$ 有
$$
[f(a_1,\ldots,a_r)]=i_1\vee\cdots\vee i_r .
$$

**证明。** 若所有 $a_\ell$ 和 $b$ 属同一类，P4 给 $f(a_1,\ldots,a_r)\cdot b=f(a_1,\ldots,a_r)$；P5 给 $b\cdot f(a_1,\ldots,a_r)=b\cdot a_1\cdots a_r=b$。故运算结果与 $b$ 等价，证明纤维为子代数。

对一般情形，令 $c=a_1\cdots a_r$，其类已是各指标之并，再令 $u=f(a_1,\ldots,a_r)$。由 P5 与 P1 得 $u\cdot c=u\cdot f(a_1,\ldots,a_r)=u$；另外 $c\cdot u=c\cdot a_1\cdots a_r=c\cdot c=c$。故 $u\sim c$，正是所需的指标等式。特别地，$\sim$ 不只是探针运算的同余，也是原代数的同余。$\square$

## 44.3 确定目标纤维后，第二个参数的值无关

**定理 44.3（Płonka 分解）。** 给满足 P1–P5 的划分函数，令 $I=A/{\sim}$ 且以 $A_i$ 为等价类。对固定的 $i\le j$ 定义
$$
p_{ij}(a)=a\cdot b\qquad(a\in A_i,\ b\in A_j).
$$
这与 $A_j$ 中代表 $b$ 的选择无关，得到半格指标系统的同态和转运律；按上一章构造的 Płonka 和恰复原原代数 $A$。

**证明。** 因 $i\le j$，命题 44.1 保证 $[a\cdot b]=i\vee j=j$，故值在目标层。若 $b,b'\in A_j$，则 $b\cdot b'=b$ 与 $b'\cdot b=b'$。将 P3 用在固定首因子 $a$ 上，得
$$
a\cdot b=a\cdot(b\cdot b')
=a\cdot(b'\cdot b)=a\cdot b'.
$$
得到独立性。$p_{ii}$ 为恒等，因为同一类中 $a\cdot b=a$。若 $i\le j\le k$，取 $b\in A_j,c\in A_k$，则 $b\cdot c\in A_k$，所以
$$
p_{jk}(p_{ij}(a))=(a\cdot b)\cdot c
=a\cdot(b\cdot c)=p_{ik}(a).
$$
同态性对每个基本符号由 P4 直接给出。若计算 $u=f(a_1,\ldots,a_r)$，令 $j=i_1\vee\cdots\vee i_r$，引理 44.2 说明 $u\in A_j$。任选 $b\in A_j$，同层性质给 $u\cdot b=u$，再通过 P4 得
$$
u=f(a_1\cdot b,\ldots,a_r\cdot b)
=f^{A_j}(p_{i_1j}(a_1),\ldots,p_{i_rj}(a_r)).
$$
右侧恰为 Płonka 和的定义，底集合也已经是各纤维不交并。$\square$

## 44.4 反方向：标准探针一定适用

在给定半格系统的和中，对 $a\in A_i,b\in A_j$ 定义
$$
a\cdot b=p_{i,i\vee j}(a).
$$
P1 来自恒等转运；P2、P3 的两侧都把同一个 $a$ 送到 $i\vee j\vee k$（其中 $c\in A_k$）。对于 P4，两侧都将原 $f$ 的各输入转到所有输入层与 $b$ 所在层的共同并，再由该层计算 $f$；此处只使用转运的复合与同态性。对于 P5，两侧均把固定首元素 $b$ 送到全部参数层及其所在层的共同并。故这确为划分函数。恢复的等价类就是原纤维：同层时探针不动；若 $a\cdot b=a$ 且 $b\cdot a=b$，不交底集合给 $i\vee j=i=j$，所以指标相同。

有时不必额外添加探针。若原签名存在一个语法中恰使用 $x,y$ 两变量的项 $t(x,y)$，且每个纤维满足 $t(x,y)\approx x$，那么命题 43.1 说明它在半格和中正给标准探针。譬如格纤维可用 $x\land(x\lor y)$；这个项在各纤维内部吸收第二变量，却在和里把第一变量送往两层的并。

五组条件的分工不可忽略：如仅取二点链 $\{0,1\}$ 上的探针为最大值、原签名只含常值型的**一元运算** $f(x)=1$（不是零元运算），则 P1–P4 成立，却在 $a=b=0$ 时违反 P5。其探针的纤维为各个单点，$\{0\}$ 不是原签名的子代数，不能直接按定理分解。

关于划分函数的经典出处参见 [Płonka 的论文](https://doi.org/10.4064/fm-61-2-183-189)，及[现代关于划分函数的研究](https://arxiv.org/abs/1804.02164)。本章的结论是具给定划分函数时的完整分解，并未进一步声称没有这样一个函数的任意代数也能分解。

## 习题

<div data-mb-exercise="ch44-ex01">

**44.1** 分别取 $\cdot$ 为任意非空并半格的并运算、以及左投影 $a\cdot b=a$。只用 P1–P3 与命题 44.1，确定两种情况下的等价类和指标半格。

</div>

<div data-mb-exercise="ch44-ex02">

**44.2** 取四个元素满足 $a\sim a',b\sim b'$。不调用 P4、P5，逐步将 $(b\cdot a)\cdot(b'\cdot a')$ 化为 $b\cdot a$，再核对反向乘积，说明为何这与普通的全乘积交换律无关。

</div>

<div data-mb-exercise="ch44-ex03">

**44.3** 使用例 43.3 的两层格。以 $a=1_0$、$b=0_1$ 及 $b'=1_1$ 验证标准探针结果独立于目标层代表；同时比较 $b\cdot a$ 与 $a\cdot b$。

</div>

<div data-mb-exercise="ch44-ex04">

**44.4** 对本章给出的二点最大值探针与一元运算 $f(x)=1$，逐条验证 P1–P4 并给出 P5 的明确失败式。指出无法建立哪一步分解。

</div>

<div data-mb-exercise="ch44-ex05">

**44.5** 在任意无常元的格运算纤维的 Płonka 和上，证明项 $x\land(x\lor y)$ 具有全局的划分函数性质，并说明由该项重新构造的 $p_{ij}$ 为什么正好是原来的转运，不是仅有相同的指标。

</div>
