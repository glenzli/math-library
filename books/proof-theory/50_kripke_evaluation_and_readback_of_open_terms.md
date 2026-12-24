# 第五十章　不寻找第一个红项，先求值再读回开项

有自由变量的函数不能像一个已经闭合的程序那样把所有应用都算掉。比如，一个未知函数作用于一个已经算好的参数时，我们只能把这次应用记录下来；但若把整个项当作不能再动的文本，又会漏掉其中确实可以计算的地方。求值正规化把这两个情形分开：计算已经有意义的函数应用，把未知函数的应用留下作中立项。最后在箭头型上引入一个明确的新变量，用它试出函数的正文。关键在于任何旧变量都必须在新上下文中保住自己的位置，而且“试一个新变量”不是“任选一个现成变量”。

前置：[带类型项及正规形](09_strong_normalization_for_implication.md)、[类型化形式的 η 规则](19_eta_commutation_and_canonical_typed_forms.md)。本章的类型只有一个基型 $o$ 和箭头 $A\to B$，没有基型常量，也没有递归构造。

## 上下文、序嵌入与读回的目标

一个上下文 $\Gamma=(A_0,\ldots,A_{m-1})$ 的第 $i$ 位变量记为 $x_i$，下标是从最外层开始计算的**层号**，不是从最内层倒数的距离；其合法值是 $0\le i<m=|\Gamma|$。写 $\rho:\Gamma\hookrightarrow\Delta$ 表示单调单射且逐位保类型的映射。对固定 $\rho$，语法重命名记 $\rho_*t$；在同一类型 $A$ 的绑定符下，它使用
$$
\rho^+:\Gamma,A\hookrightarrow\Delta,A,\qquad
\rho^+(i)=\rho(i)\ (i<|\Gamma|),\qquad
\rho^+(|\Gamma|)=|\Delta|.
$$
记 $\iota_\Gamma^A:\Gamma\hookrightarrow\Gamma,A$ 为保留原层号的末尾嵌入。直接逐位得到
$$
\rho^+\iota_\Gamma^A=\iota_\Delta^A\rho .
$$
它表明先追加变量再重命名，与先改旧变量再追加，在旧槽上做出的是同一映射；新槽由 $\rho^+$ 另行指定，绝不能想当然沿用原号。

中立项 $e$ 由变量和中立应用 $e\,n$ 组成，应用的参数 $n$ 是正规项。正规项在基型 $o$ 必须是中立项，在箭头型必须形如 $\lambda_A n$，其中正文在 $\Gamma,A$ 下具有余域型。类型规定各应用的定义域与余域。如此得到的是 β 正规且 η 展长的项：应用的头最终是变量，不可能形成 β 红项；每个要交出的箭头型正规项已经以绑定符开头。中立项本身则可以有箭头型，它是暂时不能继续计算的中间数据。这两类语法同样可按上述层号重命名。

## 语义函数要能接受将来上下文中的参数

记 $V_A(\Gamma)$ 为类型 $A$ 在世界 $\Gamma$ 的值，$W_A^\rho$ 为它们沿语法嵌入的转运。按类型同时定义它们。在基型取
$$
V_o(\Gamma)=\operatorname{Ne}_o(\Gamma),\qquad W_o^\rho(e)=\rho_*e .
$$
在箭头型，$v\in V_{A\to B}(\Gamma)$ 是一族函数：对每个 $\rho:\Gamma\hookrightarrow\Delta$ 与 $a\in V_A(\Delta)$，给出 $v(\rho,a)\in V_B(\Delta)$。要求对每个 $\theta:\Delta\hookrightarrow E$ 有
$$
W_B^\theta(v(\rho,a))=v(\theta\rho,W_A^\theta a).
$$
它说同一个值在扩大的两张世界里不能任意改口。在 $\psi:\Gamma\hookrightarrow\Gamma'$ 下定义
$$
(W_{A\to B}^\psi v)(\rho,a)=v(\rho\psi,a)
\quad(\rho:\Gamma'\hookrightarrow\Delta,\ a\in V_A(\Delta)).
$$
这个包装满足箭头型所需的自然性，直接把 $v$ 自己的条件用在 $\rho\psi$ 即可。$W_A^{\mathrm{id}}=1$ 与 $W_A^{\theta\psi}=W_A^\theta W_A^\psi$ 在基型是重命名律，在箭头型是复合结合律。这里 $V_A,V_B$ 及其转运已经按严格较小的类型定义，不在本类型中循环调用自己。

要对 $\Gamma\vdash t:A$ 求值，可以选任意目标世界 $\Delta$，并给每个源层号 $i$ 一个值 $\xi_i\in V_{A_i}(\Delta)$，合称环境 $\xi$。定义
$$
\begin{aligned}
\operatorname{ev}(x_i,\xi)&=\xi_i,\\
\operatorname{ev}(t\,u,\xi)&=\operatorname{ev}(t,\xi)(\mathrm{id}_\Delta,\operatorname{ev}(u,\xi)),\\
\operatorname{ev}(\lambda_A t,\xi)(\rho,a)&=\operatorname{ev}(t,(W^\rho\xi,a)).
\end{aligned}
$$
最后一行的 $\rho$ 从现世界 $\Delta$ 去将来世界；$W^\rho\xi$ 指逐槽转运，并在环境的**末尾**放入参数 $a$。在应用时却用当前世界的恒等嵌入，因为函数与参数已在同一世界取得。

**引理 50.1（求值同转运相容）。** 对任意 $\theta:\Delta\hookrightarrow E$，
$$
W_A^\theta\operatorname{ev}(t,\xi)=\operatorname{ev}(t,W^\theta\xi).
$$
并且每个求值所得箭头族都满足上述自然性条件。

**证明。** 对项归纳。变量取同一槽；应用先用函数值的自然性，再用两个直接子项的归纳结论。抽象的族先由正文的归纳结论确保自然性：将一次求值正文的环境 $(W^\rho\xi,a)$ 沿 $\theta$ 运走，正得到 $(W^{\theta\rho}\xi,W^\theta a)$。要比较整族的转运，再在目标世界中任取更后面的嵌入与参数；两侧的正文环境一侧一次转运、另一侧分两次转运，按转运复合律逐槽相同，故值相同。$\square$

## 反射未知项，再把值读回语法

**构造 50.2。** 对固定世界 $\Gamma$，反射 $r_A^\Gamma$ 把类型 $A$ 的中立项送入 $V_A(\Gamma)$，读回 $q_A^\Gamma$ 把 $V_A(\Gamma)$ 送入同型的正规项。基型上两者都是同一个中立项的身份识别。在箭头型令
$$
\begin{aligned}
r_{A\to B}^\Gamma(e)(\rho,a)
 &=r_B^\Delta\bigl((\rho_*e)\,q_A^\Delta(a)\bigr),
   &&\rho:\Gamma\hookrightarrow\Delta,\ a\in V_A(\Delta),\\
q_{A\to B}^\Gamma(v)
 &=\lambda_A q_B^{\Gamma,A}\bigl(v(\iota_\Gamma^A,r_A^{\Gamma,A}(x_{|\Gamma|}))\bigr).
\end{aligned}
$$
第一式把未知函数的应用保留下来，只把参数读回；第二式不用原世界里恰巧同型的旧变量，而是强制创建第 $|\Gamma|$ 槽。这就是“反射”与“读回”相互调用却仍按类型终止的原因：式中用于反射或读回的都是真子类型。

**证明（定义良好与重命名）。** 按类型同时归纳二者与重命名相容。基型显然。箭头反射的自然性把应用的头与参数分别转运：前者由语法复合律得到 $\theta_*\rho_*e=(\theta\rho)_*e$，后者由 $q_A$ 的归纳性质从 $q_A^\Delta(a)$ 变成 $q_A^E(W_A^\theta a)$，最后由 $r_B$ 的归纳性质合起。这个计算也说明改变起始世界时，反射与 $W_{A\to B}$ 的前置复合相符。箭头读回时，在绑定符下用 $\rho^+$ 运送正文，其动作把 $x_{|\Gamma|}$ 变成 $x_{|\Delta|}$；用 $r_A$ 的归纳相容性、箭头值的自然性和 $\rho^+\iota_\Gamma^A=\iota_\Delta^A\rho$，即可得到目标世界的同一读回式。两式的结果分别合法，是因为中立头作用于正规参数仍中立，正规正文加一个绑定仍正规。$\square$

取标准环境 $\xi^\Gamma_i=r_{A_i}^\Gamma(x_i)$，定义最终输出
$$
\operatorname{nf}_\Gamma(t)=q_A^\Gamma(\operatorname{ev}(t,\xi^\Gamma)).
$$
若要把它读成实际有限程序，基型值以有限中立语法表示；箭头值用闭包表示，其合约是接受有限嵌入及可计算的参数值后终止并返回可计算的结果值。转运只增加一个前置复合的包装，保持此合约。项求值对语法归纳：抽象闭包按合约调用已经按正文证明可终止的求值；应用调用已满足合约的函数。反射与读回再按类型归纳，只有在读回时调用一个已经满足合约的函数，提供的参数是较小类型的可计算反射值。由此标准环境中的每项都有这种表示；不是说要枚举所有世界或存下整个语义函数的无限表。历史可见 [Berger–Schwichtenberg 的求值反演论文](https://epub.ub.uni-muenchen.de/4261/)。下一章证明这份输出与原式 βη 等价，并确实可用于判等。

## 习题

<div data-mb-exercise="ch50-ex01">

**50.1** 取 $\Gamma=(o,o\to o)$、$\Delta=(o,o,o\to o)$，令 $\rho(0)=1,\rho(1)=2$。计算重命名对项 $\lambda_o(x_1\,x_2)$ 的作用，说明旧层号与新层号各去哪里。

</div>

<div data-mb-exercise="ch50-ex02">

**50.2** 在 $\Gamma=(o\to o\to o)$ 中，把中立的 $x_0$ 先反射再读回。写出两次追加后的最终项，并标出每次传给语义函数的是哪个新变量。

</div>

<div data-mb-exercise="ch50-ex03">

**50.3** 在 $\Gamma=(o\to o,o)$ 下，对 $(\lambda_o(x_0(x_0x_2)))\,x_1$ 求值并读回。说清绑定槽什么时候不再出现，以及两次未知函数应用为什么不能再被求值消掉。

</div>

<div data-mb-exercise="ch50-ex04">

**50.4** 对箭头值验证恒等转运与复合转运，并直接检查 $W_{A\to B}^\psi v$ 满足自然性；注意把两次嵌入的定义域和值域分开。

</div>

<div data-mb-exercise="ch50-ex05">

**50.5** 在 $\Gamma=(o\to o,o)$ 中，解释把箭头值 $r_{o\to o}^\Gamma(x_0)$ 用旧变量 $x_1$ 试出正文再在末尾绑一个新变量，为什么会给出错误的 η 展开。用一个二点解释展示差别。

</div>
