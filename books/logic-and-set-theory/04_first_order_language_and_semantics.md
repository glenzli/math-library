# 第四章　一阶语言、结构与量词语义

桌上有两张卡片，编号为 $0$ 和 $1$。规定每张卡片只指向另一张。现在问：“每张卡片都指向某张卡片吗？”是的。“有一张卡片，所有卡片都指向它吗？”没有。第一问允许我们看过手里的卡片再选目标，第二问却要求先选定一个目标，让它经得起所有卡片的检验。若只用两个命题字母记下这两句话，字母本身不会显示这个区别。甚至一句没有“每个”或“某个”的话，如“这张卡片指向 $0$ 号卡片”，也要等“这张”有所指才有真假。一阶语言把这几件事分开：先规定怎样写出关于对象的式子，再说明在哪些对象中、按什么规则判断这些式子。

## 符号、项与公式

“指向”要填两个位置：谁指向谁。位置有先后，也允许填入同一个对象；至于填好后陈述是否成立，要看实际的指向规则。若一个记号表示的是“翻面后得到的卡片”，它做的又是另一件事：给定输入，它返回一个对象，而不是报告真假。

**定义 4.1（有限元函数、关系与签名）**　设 $A$ 是集合，$n$ 是非负整数。记 $A^n$ 为由 $A$ 中元素组成的有序 $n$ 元组的集合，约定 $A^0=\{()\}$，其中 $()$ 是空元组。沿用前文关系与函数的约定，$A$ 上的 $n$ 元函数是从 $A^n$ 到 $A$ 的函数，给每个输入元组指定唯一的输出；$A$ 上的 $n$ 元关系是 $A^n$ 的一个子集。零元函数为唯一的输入 $()$ 指定一个元素，因而等价于选定一个常元。零元关系则是空集或 $\{()\}$。

一个**带等号的一阶签名** $L$ 规定三类互不重叠的非逻辑符号：函数符号、关系符号和常元符号。每个函数符号指定一个正整数元数，每个关系符号指定一个非负整数元数，常元符号视为零元函数符号。各类符号可以没有；要求有限的是每个符号的元数，而不是符号的总数。等号 $=$ 是逻辑符号，在每种签名中都可使用，不是一个可以任意解释的二元关系符号。

**定义 4.2（项与公式）**　固定一列彼此不同的变元符号 $V=\{x_0,x_1,\ldots\}$，它们不同于签名中的符号。下文用 $x,y,z$ 等指代变元。带等号的签名 $L$ 给出如下构造规则。

- 每个变元、每个常元符号都是**项**。若 $f$ 是 $n$ 元函数符号，$t_1,\ldots,t_n$ 都是项，则 $f(t_1,\ldots,t_n)$ 是项。
- 若 $t,u$ 是项，则 $t=u$ 是**原子公式**。若 $R$ 是 $n$ 元关系符号，$t_1,\ldots,t_n$ 都是项，则 $R(t_1,\ldots,t_n)$ 是原子公式；零元时写作 $R()$。
- 原子公式是公式。若 $\varphi,\psi$ 是公式，则 $\neg\varphi$、$(\varphi\land\psi)$、$(\varphi\to\psi)$ 都是公式。若 $x\in V$，则 $\forall x(\varphi)$ 和 $\exists x(\varphi)$ 都是公式。

项和公式只由这些规则经有限次构造得到。括号标明构造的边界，在不致混淆时可以省去。项用来指称对象，公式用来陈述条件；因此，一个关系原子不能拿去填函数符号的参数位置。

**定义 4.3（自由出现与句子）**　在 $Qx(\varphi)$ 中，$Q$ 是 $\forall$ 或 $\exists$，$\varphi$ 是这个量词的作用域。项中的一次变元出现，若处在针对该变元的某个量词的作用域内，就由最内层的那个同名量词**约束**；否则是**自由**出现。紧随量词、用来标明它约束哪个变元的符号，不计为项中的一次出现。自由与约束说的是出现的位置：同一个变元符号可以在一处自由，在另一处受约束。

记 $\operatorname{Var}(t)$ 为项 $t$ 中出现的变元集合，记 $\operatorname{FV}(\varphi)$ 为公式 $\varphi$ 中有自由出现的变元集合。原子公式的自由变元集是其中各项的变元集之并；没有参数的关系原子取空集。对复合公式，有
$$
\begin{aligned}
\operatorname{FV}(\neg\varphi)&=\operatorname{FV}(\varphi),\\
\operatorname{FV}(\varphi\circ\psi)&=\operatorname{FV}(\varphi)\cup\operatorname{FV}(\psi)
\qquad(\circ\in\{\land,\to\}),\\
\operatorname{FV}(Qx(\varphi))&=\operatorname{FV}(\varphi)\setminus\{x\}
\qquad(Q\in\{\forall,\exists\}).
\end{aligned}
$$
最后一条是说：进入量词的作用域后，原先自由的 $x$ 出现由这一层量词约束，原先已经受内层量词约束的出现并不改归这一层。没有自由变元的公式叫作**句子**。

## 结构、赋值与满足

签名只规定了 $R$ 可以接几个参数，不规定卡片怎样指向。同样，即使指向规则已经定好，带变元的 $R(x,y)$ 也还没有指定哪两张卡片。这是两种不同的缺省信息：结构给出符号的解释，赋值给出变元当前的取值。

**定义 4.4（结构与赋值）**　设 $L$ 是带等号的一阶签名。一个 $L$-结构 $\mathcal M$ 有一个非空底集 $A$。它为每个常元符号 $c$ 指定 $c^{\mathcal M}\in A$，为每个 $n$ 元函数符号 $f$ 指定函数 $f^{\mathcal M}:A^n\to A$，为每个 $n$ 元关系符号 $R$ 指定关系 $R^{\mathcal M}\subseteq A^n$。等号始终按 $A$ 中元素的同一性解释。

$\mathcal M$ 上的一个**赋值**是函数 $s:V\to A$。给定 $x\in V$ 和 $a\in A$，更新后的赋值 $s[x:=a]$ 定义为
$$
s[x:=a](v)=
\begin{cases}
a,&v=x,\\
s(v),&v\ne x.
\end{cases}
$$
更新得到一个新赋值，不改动原赋值或结构。非空要求针对底集，不针对其中解释出的关系。取定任意 $a\in A$，把所有变元都送到 $a$，就得到一个赋值。反过来，空底集使 $s(x_0)$ 无法取值；若语言还有常元，连常元的解释也无法选取。

**定义 4.5（项的解释）**　给定 $L$-结构 $\mathcal M$ 和赋值 $s$，把项 $t$ 的值记为 $\operatorname{val}_{\mathcal M,s}(t)$。固定 $\mathcal M$ 时简写为 $\operatorname{val}_s(t)$，按定义 4.2 的项构造递归计算：
$$
\begin{aligned}
\operatorname{val}_s(x)&=s(x),\\
\operatorname{val}_s(c)&=c^{\mathcal M},\\
\operatorname{val}_s(f(t_1,\ldots,t_n))
&=f^{\mathcal M}(\operatorname{val}_s(t_1),\ldots,\operatorname{val}_s(t_n)).
\end{aligned}
$$
复合项先求各参数项的值，再把它们按顺序送入解释出的函数。参数项的构造比原项短，且 $f^{\mathcal M}$ 对整个 $A^n$ 都有定义，所以计算会给出唯一的一个 $A$ 中元素。

**定义 4.6（满足与句子的真）**　给定 $L$-结构 $\mathcal M$、赋值 $s$ 和 $L$-公式 $\varphi$，记 $\mathcal M,s\models\varphi$ 表示 $\varphi$ 在 $\mathcal M$ 中被 $s$ 满足。其条件按公式的构造递归给出：

- 对 $t=u$，当且仅当 $\operatorname{val}_s(t)=\operatorname{val}_s(u)$ 时满足。左边的等号写在公式里，右边是在比较两个元素。
- 对 $R(t_1,\ldots,t_n)$，当且仅当 $(\operatorname{val}_s(t_1),\ldots,\operatorname{val}_s(t_n))\in R^{\mathcal M}$ 时满足。对 $R()$，检验的是 $()\in R^{\mathcal M}$。
- 联结词沿用前文命题逻辑的经典真值条件，各子式都用同一个 $\mathcal M,s$ 判断。$\neg\varphi$ 当且仅当 $\varphi$ 不满足时满足；$\varphi\land\psi$ 当且仅当两个子式都满足时满足；$\varphi\to\psi$ 当且仅当 $\varphi$ 不满足或 $\psi$ 满足时满足。
- 量词用更新后的赋值判断作用域：
  $$
  \begin{aligned}
  \mathcal M,s\models\forall x(\varphi)
  &\iff \text{对每个 }a\in A,\ \mathcal M,s[x:=a]\models\varphi,\\
  \mathcal M,s\models\exists x(\varphi)
  &\iff \text{存在 }a\in A\text{，使得 }\mathcal M,s[x:=a]\models\varphi.
  \end{aligned}
  $$

量词选取的是底集中的元素，不是关系符号的解释。这就是这里“一阶”的含义。对句子 $\sigma$，若每个赋值 $s$ 都满足 $\mathcal M,s\models\sigma$，就说 $\sigma$ 在 $\mathcal M$ 中为真，记为 $\mathcal M\models\sigma$。这也说明为什么不能放开非空条件而照搬定义：即使签名没有常元，一旦容许空底集，$\forall x(x=x)$ 和它的否定也会因没有任何赋值可检验而同时通过“每个赋值”的判准。

## 两个量词能交换吗

**例 4.7（先选目标，还是看过起点再选）**　取一个带等号的签名，非逻辑符号只有二元关系符号 $R$ 和常元 $c$。结构 $\mathcal D$ 的底集是 $\{0,1\}$，$c^{\mathcal D}=0$，$R^{\mathcal D}=\{(0,1),(1,0)\}$。判断
$$
\alpha=\forall x\,\exists y\,R(x,y),\qquad
\beta=\exists y\,\forall x\,R(x,y)
$$
的真假，并分析它们与 $\gamma=R(x,c)\land\exists x\,R(x,c)$ 中的自由和约束出现。对 $\gamma$，求使它满足的赋值。

**解。** 按定义 4.6，把 $R^{\mathcal D}$ 的第一个分量放在行上，第二个分量放在列上，得到原子公式的真假表：
$$
\begin{array}{c|cc}
 &0&1\\\hline
0&\text{假}&\text{真}\\
1&\text{真}&\text{假}
\end{array}
$$
判断 $\alpha$ 时，先给 $x$ 任取 $a$，再给 $y$ 选一个 $b$。依定义 4.4，$s[x:=a][y:=b]$ 在 $x,y$ 上的值分别是 $a,b$，因为后一次更新不覆盖前一次。于是只需在每一行找到一个真格：第 $0$ 行选第 $1$ 列，第 $1$ 行选第 $0$ 列。这个判断对任意初始赋值都成立，故 $\mathcal D\models\alpha$。

判断 $\beta$ 时，则要先选一列，让这一列的每一行都为真。选第 $0$ 列，第 $0$ 行为假；选第 $1$ 列，第 $1$ 行为假。两种选择都失败，故 $\mathcal D\not\models\beta$。两式中，原子里的 $x$ 均由各自的 $\forall x$ 约束，$y$ 均由各自的 $\exists y$ 约束。按定义 4.3，两式的自由变元集都是空集。

在 $\gamma$ 中，左边原子里的 $x$ 是自由的，右边原子里的 $x$ 由 $\exists x$ 约束。所以 $\operatorname{FV}(\gamma)=\{x\}$。右边总能取 $x$ 的新值为 $1$，因为 $(1,0)\in R^{\mathcal D}$。左边仍用初始赋值来判断，只在 $s(x)=1$ 时满足。故对任意 $s$，$\mathcal D,s\models\gamma$ 当且仅当 $s(x)=1$。可见，即使在同一个结构里，也不能把所有公式都当作与赋值无关。

## 满足只依赖自由变元

例 4.7 里，$\gamma$ 只读取赋值中 $x$ 的值，其他变元取什么都不影响结果。要把这个观察推广到任意公式，先看一个项会读取哪些变元。

**引理 4.8（项的值只依赖其中出现的变元）**　设 $\mathcal M$ 是带等号签名 $L$ 的结构，底集为 $A$，$t$ 是任意 $L$-项，$s,r:V\to A$ 是赋值。若对每个 $v\in\operatorname{Var}(t)$ 都有 $s(v)=r(v)$，则 $\operatorname{val}_s(t)=\operatorname{val}_r(t)$。

**证明。** 按定义 4.2 的项构造归纳。若 $t$ 是变元 $x$，两值相等就是假设中的 $s(x)=r(x)$。若 $t$ 是常元 $c$，按定义 4.5，两值都是 $c^{\mathcal M}$。若 $t=f(t_1,\ldots,t_n)$，每个参数项中的变元都出现在 $t$ 中，故 $s,r$ 在每个 $\operatorname{Var}(t_i)$ 上相同。归纳假设给出各参数项的值分别相同。定义 4.5 把这两个相同的输入元组送给同一个函数 $f^{\mathcal M}$，所得值相同。

**命题 4.9（满足的赋值无关性）**　设 $\mathcal M$ 是带等号签名 $L$ 的结构，底集为 $A\ne\varnothing$，$\varphi$ 是任意 $L$-公式，$s,r:V\to A$ 是赋值。若对每个 $v\in\operatorname{FV}(\varphi)$ 都有 $s(v)=r(v)$，则
$$
\mathcal M,s\models\varphi\quad\Longleftrightarrow\quad\mathcal M,r\models\varphi.
$$

**证明。** 按定义 4.2 的公式构造归纳。对每个子式，归纳假设适用于任意一对在该子式自由变元上相同的赋值。

若 $\varphi$ 是等式或关系原子，按定义 4.3，原子中每个项的变元都属于 $\operatorname{FV}(\varphi)$。由引理 4.8，各项在 $s,r$ 下的值分别相同。因此，定义 4.6 中的元素比较或元组的成员检验给出相同的真假。零元关系原子没有参数，两次检验的都是同一个空元组。

若 $\varphi$ 由否定、合取或蕴涵构成，按定义 4.3，每个直接子式的自由变元都属于 $\operatorname{FV}(\varphi)$。归纳假设保证各子式在两赋值下的真假分别相同。定义 4.6 的三种联结词只根据这些真假作判断，所以复合公式的真假也相同。

最后，设 $\varphi=Qx(\psi)$，其中 $Q$ 是 $\forall$ 或 $\exists$。由定义 4.3，已知 $s,r$ 在 $\operatorname{FV}(\psi)\setminus\{x\}$ 上相同；不能直接假定它们在 $\operatorname{FV}(\psi)$ 上也相同。任取 $a\in A$，比较 $s[x:=a]$ 与 $r[x:=a]$。若 $v\in\operatorname{FV}(\psi)$ 且 $v=x$，两个更新都给出 $a$；若 $v\ne x$，定义 4.4 保留原值，两值由假设相等。于是归纳假设给出
$$
\mathcal M,s[x:=a]\models\psi
\quad\Longleftrightarrow\quad
\mathcal M,r[x:=a]\models\psi.
$$
这个等价对每个 $a\in A$ 都成立。若 $Q=\forall$，左边对每个 $a$ 成立当且仅当右边对每个 $a$ 成立；若 $Q=\exists$，左边有一个见证当且仅当右边有一个见证。由定义 4.6，两种量词情形都得到所需的等价。

**推论 4.10（句子只需检验一个赋值）**　对任意非空底集上的带等号 $L$-结构 $\mathcal M$、任意 $L$-句子 $\sigma$ 和任意一个赋值 $s$，$\mathcal M\models\sigma$ 当且仅当 $\mathcal M,s\models\sigma$。

**证明。** 由定义 4.3，$\operatorname{FV}(\sigma)=\varnothing$，所以任意两个赋值都满足命题 4.9 的一致条件。若给定的 $s$ 满足 $\sigma$，每个赋值都满足它，因而由定义 4.6 有 $\mathcal M\models\sigma$。反向直接来自同一定义。非空底集保证有赋值可供检验。

**例 4.11（两个边界）**　“只依赖自由变元”不等于“每个自由变元都会影响真假”。例如，$x=x$ 的自由变元集是 $\{x\}$，但按定义 4.5 和 4.6，在任意非空结构、任意赋值下，左右两边的值都是 $s(x)$，公式总满足。另一方面，句子的真假与赋值无关，并不意味着与结构无关。保留例 4.7 的底集和常元解释，只把 $R$ 改为空关系，句子 $\alpha$ 就由真变假：当 $x$ 取 $0$ 时，已没有任何 $y$ 的取值能使 $R(x,y)$ 满足。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1**　签名的非逻辑符号为常元 $c$、一元函数符号 $f$ 和二元关系符号 $R$。判断下列各式是项、公式，还是两者都不是。对每个公式写出自由变元集，指出其中受约束的变元出现。
$$
f(c),\qquad R(f(c),x),\qquad R(f(c)),\qquad f(R(x,c)),\qquad
\bigl(\forall x(R(f(x),y))\bigr)\to(f(c)=x).
$$

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2**　设结构 $\mathcal M$ 的底集为 $\{0,1,2\}$，常元 $c$ 解释为 $0$，一元函数符号 $f$ 解释为 $0\mapsto1,\ 1\mapsto2,\ 2\mapsto0$。取赋值 $s$，使 $s(x)=2$、$s(y)=1$。求项 $f(f(x))$ 在 $s$ 下的值，再判断
$$
\varphi=\exists x\bigl((f(x)=y)\land(f(f(x))=c)\bigr)
$$
在 $s$ 和 $s[y:=2]$ 下是否满足。写出 $\operatorname{FV}(\varphi)$，说明初始的 $x$ 值有无影响。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3**　设 $\mathcal M$ 是任意非空 $L$-结构，$\varphi$ 是任意 $L$-公式，且 $x\notin\operatorname{FV}(\varphi)$。证明：对每个赋值 $s$，$\forall x(\varphi)$、$\exists x(\varphi)$ 和 $\varphi$ 在 $\mathcal M,s$ 下同真同假。指出证明在哪里用到了底集非空。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4**　设签名的唯一非逻辑符号是二元关系符号 $R$。证明在任意非空结构中，若 $\exists y\,\forall x\,R(x,y)$ 为真，则 $\forall x\,\exists y\,R(x,y)$ 为真。使逆向推断失败的最小底集有多大？在底集 $\{0,1\}$ 上列出所有使逆向推断失败的 $R$ 的解释。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5**　设 $\varphi,\psi$ 是同一签名下的公式。比较
$$
\exists x(\varphi\land\psi),\qquad
(\exists x(\varphi))\land(\exists x(\psi)).
$$
证明在任意非空结构、任意赋值下，满足第一式就满足第二式。给出一个满足第二式但不满足第一式的例子。再证明：若 $x\notin\operatorname{FV}(\psi)$，则两式在每个结构的每个赋值下同真同假。

</div>
