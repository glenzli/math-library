# 第一章　用多重集记录乘法相继式

如果手中有一个 $p$ 和一个把 $p$ 变成 $q$ 的条件，就可以得到 $q$。要同时得到 $p$ 和 $q$，还需要另一枚 $p$。线性逻辑把这类差别记录在推导的左侧。每个前提出现都有自己的位置，使用两个子证明时必须决定哪一枚前提交给哪一支。本章定义单结论演算中的张量、乘法单位和线性蕴涵，随后给出一个可以手算的守恒条件来排除不可能的推导。

## 1.1 公式与有限多重集

固定一个命题原子集合 $P$。公式从原子 $p\in P$、常量 $1$、二元联结词 $\otimes$ 和 $\multimap$ 生成。$A\otimes B$ 称为张量，$1$ 为乘法单位，$A\multimap B$ 为线性蕴涵。本书只用这三个构造，得到带单位的直觉主义线性逻辑乘法片段。

**定义 1.1（相继式）。** 相继式 $\Gamma\vdash C$ 的右侧是一个公式。左侧 $\Gamma$ 是有限多重集，允许同一公式有多个出现。$\Gamma,\Delta$ 表示多重集相加，$\Gamma,A$ 表示加入一次 $A$，$\varnothing$ 为空背景。书写次序无关紧要，但两次出现与一次出现不同。在讨论树中的某条分支时，可以暂时给一个出现加标记，从而沿着规则追踪它。

例如 $p,p\multimap q\vdash q$ 用一枚 $p$ 得到 $q$。表达 $q$ 和另外一枚 $p$ 时，目标写成 $q\otimes p$。右侧的这个构造将在两个子证明间分配前提。

## 1.2 相继式规则

恒等、乘法单位与张量规则如下。叶子上没有前提，$\mathrm{id}$ 中的两侧公式相同，且左侧恰有一次出现。
$$
\frac{}{A\vdash A}\ \mathrm{id}
\qquad
\frac{}{\varnothing\vdash 1}\ 1R
\qquad
\frac{\Gamma\vdash C}{\Gamma,1\vdash C}\ 1L
$$
$$
\frac{\Gamma,A,B\vdash C}{\Gamma,A\otimes B\vdash C}\ \otimes L
\qquad
\frac{\Gamma\vdash A\quad\Delta\vdash B}
     {\Gamma,\Delta\vdash A\otimes B}\ \otimes R .
\tag{1.1}
$$
在线性蕴涵的左规则中，一支用 $\Gamma$ 取得输入 $A$，另一支在独立的 $\Delta$ 中接收输出 $B$。右规则把一次输入 $A$ 从左背景移入蕴涵。
$$
\frac{\Gamma\vdash A\quad\Delta,B\vdash C}
     {\Gamma,\Delta,A\multimap B\vdash C}\ \multimap L
\qquad
\frac{\Gamma,A\vdash B}{\Gamma\vdash A\multimap B}\ \multimap R .
\tag{1.2}
$$
组合两段证明时，还可使用切规则
$$
\frac{\Gamma\vdash A\quad\Delta,A\vdash C}{\Gamma,\Delta\vdash C}\ \mathrm{cut}.
\tag{1.3}
$$
把第二支左侧被切的那个 $A$ 标出来，就能指定由第一支补上的那一次出现。$\mathrm{cut}$ 加入后得到本书的带切演算，去掉该规则得到无切演算。两支规则中的背景总按多重集相加。规则表中没有任意加入前提的弱化，也没有将两次出现合为一次的收缩。交换已由多重集约定实现。

**例 1.2（把两个输入交给不同分支）。** 由 $p\vdash p$ 和 $q\vdash q$ 用 $\multimap L$ 得 $p,p\multimap q\vdash q$。另有 $p\vdash p$，于是
$$
\frac{\dfrac{p\vdash p\quad q\vdash q}{p,p\multimap q\vdash q}\ \multimap L
      \qquad p\vdash p}
     {p,p,p\multimap q\vdash q\otimes p}\ \otimes R .
$$
第一枚 $p$ 交给蕴涵取得 $q$，另一枚 $p$ 交给张量的右支。若左侧少一枚 $p$，这两步就不能使用同一份背景。下一节证明无论怎样改写推导，仍无法修复少掉的那一次出现。

## 1.3 原子出现的带符号守恒

令 $\mathbb Z^{(P)}$ 为在 $P$ 上有限支持的整系数向量组，$e_p$ 为 $p$ 的单位向量。给公式赋权
$$
w(p)=e_p,\qquad
w(1)=0,\qquad
w(A\otimes B)=w(A)+w(B),\qquad
w(A\multimap B)=w(B)-w(A).
\tag{1.4}
$$
多重集的权重 $w(\Gamma)$ 是各次出现权重之和，空背景权重为 $0$。

**命题 1.3（权重平衡）。** 若 $\Gamma\vdash C$ 可导，则 $w(\Gamma)=w(C)$。结论也适用于带切的推导。

**证明。** 对证明树归纳。恒等规则两边相同，$1R$ 两边为零，$1L$ 只加权重为零的一项。$\otimes L$ 把 $w(A)+w(B)$ 换成相同的 $w(A\otimes B)$。$\otimes R$ 将两个前提等式相加，也保持结论等式。$\multimap R$ 从 $w(\Gamma)+w(A)=w(B)$ 得 $w(\Gamma)=w(A\multimap B)$。对 $\multimap L$，前提等式为 $w(\Gamma)=w(A)$ 和 $w(\Delta)+w(B)=w(C)$，所以
$$
w(\Gamma)+w(\Delta)+w(A\multimap B)
=w(A)+w(\Delta)+w(B)-w(A)=w(C).
$$
对切规则，用 $w(\Gamma)=w(A)$ 替换 $w(\Delta)+w(A)=w(C)$ 中右支所用的那个权重，得到 $w(\Gamma,\Delta)=w(C)$。全部规则都保持权重平衡。$\square$

由此 $p,p\multimap q\not\vdash q\otimes p$，因为两侧权重分别是 $e_q$ 与 $e_q+e_p$。同样，$p\vdash p$ 的一个任意加前提的弱化实例会得到 $p,p\vdash p$，它违反权重平衡。张量右规则给出 $p,p\vdash p\otimes p$，对左边两枚 $p$ 收缩就会得到 $p\vdash p\otimes p$，也违反平衡。权重相等只是必要条件。第二章将用无切证明搜索排除若干确实平衡的相继式。

本章的单结论、多重集形式可与 Pfenning 讲义的乘法单位、张量和线性蕴涵规则对照。[Pfenning，《Sequent Calculus for Intuitionistic Linear Logic》](https://www.cs.uoregon.edu/research/summerschool/summer22/lectures/Pfenning5notes.pdf#page=2)

## 习题

<div data-mb-exercise="ch01-ex01">

**练习 1.1。** 构造 $\varnothing\vdash(p\otimes q)\multimap(q\otimes p)$ 的无切推导。写出张量右规则的两个背景。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2。** 构造 $\varnothing\vdash(p\multimap q)\multimap((q\multimap r)\multimap(p\multimap r))$ 的无切推导。先用两次蕴涵左规则得到 $p,p\multimap q,q\multimap r\vdash r$。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3。** 给出 $\varnothing\vdash1$ 和 $p,1\vdash p$ 的推导，并用权重说明 $p\vdash1$ 不可导。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4。** 判断 $p,p\multimap q,q\multimap r\vdash r\otimes q$ 是否可导。再给出加入一枚 $q$ 后的推导，并指定张量右规则怎样划分背景。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5。** 若相继式 $\Gamma\vdash C$ 中的所有公式都只用原子、$1$ 和 $\otimes$，证明权重相等当且仅当相继式可导，而且可选一个无切推导。提示是先把左边的张量与单位拆到原子多重集。

</div>
