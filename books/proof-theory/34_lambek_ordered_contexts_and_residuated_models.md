# 第三十四章　输入从左边用还是右边用，为什么要分成两种蕴涵

把相继式的前提理解为一串依次出现的输入，交换两个位置就可能改变结果。比如字符串接在左边与接在右边是两种不同的操作，试图「消去同一个输入」时也应区分这两个方向。本章用带单位的 Lambek 演算保留前提的次序。它的两种除法不但是不同的推导规则，也是在非交换乘法两侧各自取的余量。

## 34.1 前提是序列，不是集合

公式由原子、单位 $1$、乘积 $A\cdot B$、左除 $A\backslash B$ 与右除 $B/A$ 构成。相继式 $\Gamma\Rightarrow B$ 的 $\Gamma$ 是可以为空的有限序列，逗号表示按写出顺序拼接。本文采用带单位且准许空前提的版本；不设交换、削弱或收缩规则。恒等、切割与单位规则为
$$
 \frac{}{A\Rightarrow A}\ \mathrm{Id},\qquad
 \frac{\Gamma\Rightarrow A\quad\Delta,A,\Theta\Rightarrow C}
      {\Delta,\Gamma,\Theta\Rightarrow C}\ \mathrm{Cut},\qquad
 \frac{}{\Rightarrow 1}\ 1R,\qquad
 \frac{\Delta,\Theta\Rightarrow C}{\Delta,1,\Theta\Rightarrow C}\ 1L .
 \tag{34.1}
$$
切割指定右前提中 $A$ 的一个出现，把 $\Gamma$ 整段插入该位置。

乘积的引入把上下文分成两段，使用则把两个邻接的输入打包：
$$
 \frac{\Gamma\Rightarrow A\quad\Lambda\Rightarrow B}
      {\Gamma,\Lambda\Rightarrow A\cdot B}\ \cdot R,\qquad
 \frac{\Delta,A,B,\Theta\Rightarrow C}
      {\Delta,A\cdot B,\Theta\Rightarrow C}\ \cdot L .
 \tag{34.2}
$$
两种除法的引入从相反端点卸下一个公式：
$$
 \frac{A,\Gamma\Rightarrow B}{\Gamma\Rightarrow A\backslash B}\ \backslash R,
 \qquad
 \frac{\Gamma,A\Rightarrow B}{\Gamma\Rightarrow B/A}\ /R.
 \tag{34.3}
$$
而使用规则必须把能产生 $A$ 的上下文放回相同的一侧：
$$
 \frac{\Lambda\Rightarrow A\quad \Delta,B,\Theta\Rightarrow C}
      {\Delta,\Lambda,A\backslash B,\Theta\Rightarrow C}\ \backslash L,
 \qquad
 \frac{\Lambda\Rightarrow A\quad \Delta,B,\Theta\Rightarrow C}
      {\Delta,B/A,\Lambda,\Theta\Rightarrow C}\ /L .
 \tag{34.4}
$$
例如 $A,A\backslash B\Rightarrow B$ 和 $B/A,A\Rightarrow B$ 可分别从两个恒等前提得到；调换前提并不属于同一个规则。

## 34.2 有序乘法的两条余量等式

一个有序幺半群 $(M,\le,\cdot,1)$ 的乘法在两侧分别单调。若对每对 $a,b\in M$ 都有使下式成立的左右剩余，便称其为剩余有序幺半群：
$$
 a\cdot x\le b\quad\Longleftrightarrow\quad x\le a\backslash b,\qquad
 x\cdot a\le b\quad\Longleftrightarrow\quad x\le b/a .
 \tag{34.5}
$$
原子可任取幺半群元素作值，顺序乘出前提的值，空前提解释为 $1$。相继式成立即前提乘积不超过结论值。

**命题 34.1（可靠性）。** (34.1)–(34.4) 的每条规则在所有剩余有序幺半群中保持成立，故可导相继式在这些模型中都成立。

**证明。** 恒等、单位与乘积规则分别由序的反身性、幺元等式、乘法单调性和结合律给出。切割把一段乘积换成一个更大的元素，在任何固定前缀和后缀里，乘法单调性保证不等式方向不变。除法右规则正是 (34.5)。除法左规则用
$$
 a\cdot(a\backslash b)\le b,\qquad (b/a)\cdot a\le b,
$$
因为能产生 $a$ 的 $\Lambda$ 的值至多为 $a$；将上述相邻两项与给定的前缀、后缀相乘，再接第二个前提即可。这里始终保持因子的次序，不需要任何交换律。$\square$

一个具体模型是自由幺半群的语言：元素是有限字母表上所有有限字的任意子集，序为包含，乘积为拼接语言，单位是只含空字的单点语言。固定语言 $A,B$ 时，
$$
 A\backslash B=\{w:\forall u\in A,\ uw\in B\},\qquad
 B/A=\{w:\forall u\in A,\ wu\in B\}.
 \tag{34.6}
$$
代入拼接语言的成员条件即得 (34.5)。例如 $A=\{a\}$、$B=\{ab\}$，左除为 $\{b\}$，右除为空。这已经足以驳回允许随意交换前提的猜测。

## 34.3 从推导形成一个能检出失败的模型

**定理 34.2（代数完备性）。** 若某相继式在所有剩余有序幺半群模型中成立，则它可由 (34.1)–(34.4) 推导。此定理允许切割。

**证明。** 在公式上定义预序 $A\preceq B$ 当且仅当 $A\Rightarrow B$ 可导；恒等给反身性，切割给传递性。按互相可导取等价类。乘积在两输入分别单调：若 $A\preceq A'$、$B\preceq B'$，先用 $\cdot R$ 得 $A,B\Rightarrow A'\cdot B'$，再用 $\cdot L$ 得 $A\cdot B\preceq A'\cdot B'$。因此类上的乘积良定义。

对任意上下文 $\Gamma$，令 $m(\Gamma)$ 是它按次序的乘积（空序列用 $1$）。乘积右规则给 $\Gamma\Rightarrow m(\Gamma)$。若 $\Gamma\Rightarrow C$ 可导，可用乘积左规则合并成 $m(\Gamma)\Rightarrow C$；空序列用 $1L$。反向从 $m(\Gamma)\Rightarrow C$ 出发用切割与 $\Gamma\Rightarrow m(\Gamma)$，得到原相继式。因此不同括号的乘积给相同的类，插入或删除单位也不改变类（在上下文处插入用 $1L$，删除用 $\Rightarrow1$ 切割）。这给出有序幺半群。

在这个预序里，$A\cdot X\preceq B$ 等价于 $A,X\Rightarrow B$ 可导，一边用乘积左规则，另一边用乘积右规则加切割。再由 $\backslash R$ 和把 $X\Rightarrow A\backslash B$ 切入 $A,A\backslash B\Rightarrow B$，这又等价于 $X\preceq A\backslash B$。改为讨论 $X\cdot A$，让被卸下的公式处在右端，用右除规则得到 $X\cdot A\preceq B$ 当且仅当 $X\preceq B/A$。这些余量由各自不等式的解集唯一确定为等价类，故不依赖公式代表。将原子解释为自身的类，公式的语义就是其类；若相继式在该模型中成立，就有 $m(\Gamma)\preceq C$，于是它可导。$\square$

## 习题

<div data-mb-exercise="ch34-ex01">

**34.1** 在两字母自由幺半群的语言模型中，取 $A=\{a\}$、$B=\{b\}$、$C=\{ab\}$。分别计算 $A\backslash C$、$C/B$、$B\backslash C$ 与 $C/A$，并说明查找的空字是否影响结果。

</div>

<div data-mb-exercise="ch34-ex02">

**34.2** 写出 $A,A\backslash B\Rightarrow B$ 及 $B/A,A\Rightarrow B$ 的无切推导。再用 (34.6) 给一个 $A\backslash B,A\Rightarrow B$ 不成立的具体语言解释。

</div>

<div data-mb-exercise="ch34-ex03">

**34.3** 直接由两条余量等式证明 $(a\cdot b)\backslash c=b\backslash(a\backslash c)$ 及 $c/(a\cdot b)=(c/b)/a$。根据定理 34.2，说明对应公式可互相导出。

</div>

<div data-mb-exercise="ch34-ex04">

**34.4** 给出 $(A\cdot B)\cdot C\Rightarrow A\cdot(B\cdot C)$ 的无切推导，并写出反向的构造。为什么结合律不允许把 $A,B,C$ 排成另一个次序？

</div>

<div data-mb-exercise="ch34-ex05">

**34.5** 用语言模型分别说明削弱规则和收缩规则不能普遍用于这个演算。要给可导的前提相继式与不可导的删改结果，避免只列举恰好在某一解释下为真的前提。

</div>

[查看本章题解](SOLUTIONS.md#第三十四章)
