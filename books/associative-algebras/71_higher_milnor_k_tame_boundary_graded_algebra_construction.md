# 第七十一章　高阶 Milnor K 环与温和边界的代数构造

此前已经在 Milnor $K_2$ 中构造温和剩余，并逐项检查 Steinberg 关系。对于高阶符号 $\{a_1,\ldots,a_n\}$，还希望把一个赋值方向剥去，得到剩余域上的 $(n-1)$ 阶符号。若只有一个参数是均匀化元，这个边界的形式很自然；若多个参数都含有均匀化元，则需要处理它们的交换符号以及两个均匀化元的乘积。本章用一个显式的分次代数构造同时严格定义所有次数上的温和边界，并证明它与所选均匀化元无关。

## 71.1 Milnor K 理论的分次环

对于域 $F$，以乘法阿贝尔群 $F^\times$ 作次数一的 $\mathbb Z$ 模。令
$$
 T(F^\times)=\bigoplus_{n\ge0}(F^\times)^{\otimes_\mathbb Z n}
$$
为张量代数（$n=0$ 项为 $\mathbb Z$，乘法为连接张量）。定义 Milnor K 环
$$
 K_*^M(F)=T(F^\times)/
 \big\langle a\otimes(1-a):a\in F\setminus\{0,1\}\big\rangle,
 \tag{71.1}
$$
其中分母为由这些次数二元素生成的双边分次理想。其次数 $n$ 部分记作 $K_n^M(F)$，生成元记为 $\{a_1,\ldots,a_n\}$（$a_i\in F^\times$）。于是 $K_0^M(F)=\mathbb Z$，$K_1^M(F)=F^\times$（在分次环中采用加法群记号），而 $K_2^M(F)$ 与第六十八章的定义完全一致。

在任意次数上，符号分别对每个参数双线性（这里指把参数乘法送到群加法），并在相邻两个参数为 $a,1-a$ 时消失。反过来，在给定次数上，这些正是张量积与次数二关系生成的全部关系：双边理想的该次数部分由在一个次数二关系的左右分别附加张量后线性张成。

第六十八章已由 Steinberg 关系推导出次数二身份
$$
 \{a,b\}=-\{b,a\},\qquad
 \{a,a\}=\{a,-1\},\qquad \{a,-a\}=0.
$$
在高阶群中将这些等式乘以任意左、右符号，得到任意相邻参数可交换但带负号。因此两个纯符号的乘法交换了两组参数时恰产生 $(-1)^{pq}$（如果长度分别为 $p,q$），线性延拓即
$$
 rs=(-1)^{pq}sr
 \quad(r\in K_p^M(F),\ s\in K_q^M(F)).
 \tag{71.2}
$$
这是分次交换性而非通常交换性。值得注意的是，次数一的平方未必为零：$\{a\}^2=\{a,-1\}$，隔壁参数相同只意味着平方被二消去。记 $\lambda=\{-1\}\in K_1^M(F)$，则 $2\lambda=\{(-1)^2\}=0$。

## 71.2 从离散赋值得到两个形式方向

设 $v:F^\times\to\mathbb Z$ 是一个值群等于全体整数的离散赋值，剩余域为 $\kappa$。选均匀化元 $\pi$ 满足 $v(\pi)=1$。任意 $a\in F^\times$ 唯一写成 $a=u\pi^r$，其中 $r=v(a)$、$u$ 为赋值环单位。记 $\operatorname{ac}_\pi(a)=\bar u\in\kappa^\times$。上一章证明在次数二时，把每个参数换为其角分量给出专门化同态，而温和剩余记录其中的一份均匀化方向。

在高阶环中我们希望构造一个映射，它将单位符号送为剩余域符号，将 $\{\pi\}$ 送为一个新的次数一元素 $\epsilon$。由于 Milnor K 环分次交换，新的元素应满足
$$
 \epsilon r=(-1)^j r\epsilon
 \quad(r\in K_j^M(\kappa)).
$$
又由 $\{\pi,\pi\}=\{\pi,-1\}$，希望新元素的平方等于 $\epsilon\{-1\}$，而 $\epsilon\{-1\}=-\{-1\}\epsilon=\{-1\}\epsilon$（因为 $2\{-1\}=0$）。所以令
$$
 R=K_*^M(\kappa),\qquad\lambda=\{-1\}\in R_1,\qquad
 \epsilon^2=\lambda\epsilon.
 \tag{71.3}
$$
下一节检验这些关系确实定义一个结合分次代数，并且任意元素有唯一的常数项与一阶 $\epsilon$ 项，不需要形式地假定此种表达可以约化。

## 71.3 一个二项自由的分次代数

对分次环 $R$，令符号自同构 $\sigma$ 在齐次次数 $j$ 上取 $\sigma(r)=(-1)^jr$。它满足 $\sigma(rs)=\sigma(r)\sigma(s)$，且 $\sigma^2=\operatorname{id}$。构造由有限形式和 $\sum_{i\ge0}r_i\epsilon^i$ 组成的多项式型环，规定乘法
$$
 (r\epsilon^i)(s\epsilon^j)=r\sigma^i(s)\epsilon^{i+j},
$$
再对有限和双线性延拓。利用 $\sigma$ 是环自同构，左右三项相乘均给 $r\sigma^i(s)\sigma^{i+j}(t)\epsilon^{i+j+k}$，故乘法结合。令 $\epsilon$ 具有次数一，乘法对总次数分次相容。

在这个环中令 $q=\epsilon^2-\lambda\epsilon$。对任意齐次 $r\in R_j$，有 $\epsilon^2r=r\epsilon^2$，且
$$
 \lambda\epsilon r=(-1)^j\lambda r\epsilon
 =(-1)^j(-1)^j r\lambda\epsilon=r\lambda\epsilon
$$
（用了 $R$ 的分次交换性）。所以 $q$ 与任何 $r$ 交换。又 $\epsilon\lambda=-\lambda\epsilon=\lambda\epsilon$，因为 $2\lambda=0$，故 $q$ 也与 $\epsilon$ 交换。于是 $q$ 是中央元素，它生成的双边理想恰为所有 $q$ 的多项式倍数。

定义 $\mathcal T=R[\epsilon;\sigma]/(q)$。因 $q$ 的最高 $\epsilon$ 次数为二且首系数一，可以通过反复替换 $\epsilon^2=\lambda\epsilon$ 将任意有限多项式化为
$$
 a+b\epsilon.
$$
并且这一表达唯一：如果非零多项式 $P$ 的最高 $\epsilon$ 次数为 $d$，那么 $Pq$ 的最高次项来自 $P\epsilon^2$，其系数就是 $P$ 的非零首系数，而 $-P\lambda\epsilon$ 的最高次数至多为 $d+1$，故 $Pq$ 的最高次数为 $d+2$。因此非零理想元素不可能只有次数零或一次。这个论证即使 $R$ 本身有扭元或零因子也成立，因为被乘的首系数是一。于是作为分次阿贝尔群，
$$
 \mathcal T_n=R_n\oplus R_{n-1}\epsilon
 \qquad(n\ge0),
 \tag{71.4}
$$
其中约定 $R_{-1}=0$。这给出一个真正的结合代数，而不是只记录几条形式交换关系的启发式记法。

## 71.4 Steinberg 关系在扩展代数中消失

定义次数一映射
$$
 F^\times\longrightarrow\mathcal T_1,\qquad
 a\longmapsto\{\operatorname{ac}_\pi(a)\}+v(a)\epsilon.
 \tag{71.5}
$$
角分量乘法性与赋值加法性保证它是从乘法群至加法群的同态。因此可诱导张量代数映射。验证其消去所有 Steinberg 关系，即对 $a\ne0,1$ 证明 $a$ 与 $1-a$ 的两个像的乘积为零。

若 $v(a)>0$，则 $v(1-a)=0$ 且角分量为一，故 $1-a$ 的像为零。若 $v(a)=0,v(1-a)>0$，则 $a$ 的角分量为一且赋值零，所以其像为零。若两值均为零，两个角分量恰是剩余域中 $\bar a$ 与 $1-\bar a$，而它们非零，乘积按 $R$ 中的 Steinberg 关系为零。

剩下 $v(a)=q_0<0$ 的情形。此时 $v(1-a)=q_0$，角分量为 $-\operatorname{ac}_\pi(a)$。写 $A=\{\operatorname{ac}_\pi(a)\}\in R_1$，则两个像分别为 $A+q_0\epsilon$、$A+\lambda+q_0\epsilon$。它们的乘积为
$$
 \begin{aligned}
 (A+q_0\epsilon)(A+\lambda+q_0\epsilon)
 &= A(A+\lambda)+q_0 A\epsilon
    -q_0(A+\lambda)\epsilon+q_0^2\lambda\epsilon\\
 &= (q_0^2-q_0)\lambda\epsilon=0.
 \end{aligned}
$$
第一项 $A(A+\lambda)$ 为 $\{u,-u\}$，已由 68.2 证明为零；剩余项等于零，因为整数 $q_0(q_0-1)$ 为偶数且 $2\lambda=0$。这里 $q_0$ 可为负，不影响该偶数性质。

因此 (71.5) 确实下降为分次环同态
$$
 \Phi_\pi:K_*^M(F)\longrightarrow\mathcal T.
 \tag{71.6}
$$
这个验证同时解决了多个参数含有均匀化元时出现的全部 Steinberg 约束，而无须为每个次数重复一套符号分类论证。

## 71.5 温和边界的定义与唯一性

通过 (71.4)，将 $\Phi_\pi(\xi)$ 在次数 $n$ 中唯一表达为
$$
 \Phi_\pi(\xi)=s_\pi(\xi)+\partial_v(\xi)\epsilon,
 \qquad
 s_\pi(\xi)\in K_n^M(\kappa),\quad
 \partial_v(\xi)\in K_{n-1}^M(\kappa).
 \tag{71.7}
$$
常数项投影是环同态（乘法不把任何含 $\epsilon$ 的项送为非零常数项），因此 $s_\pi$ 正是按角分量更换符号参数的高阶专门化。第二项系数是群同态，称为温和边界，这里使用均匀化元在最后的符号约定。若所有 $u_i$ 为赋值环的单位，则
$$
 \begin{aligned}
 \partial_v\{u_1,\ldots,u_n\}&=0,\\
 \partial_v\{u_1,\ldots,u_{n-1},\pi\}
 &=\{\bar u_1,\ldots,\bar u_{n-1}\}.
 \end{aligned}
 \tag{71.8}
$$
在 $n=1$ 时，右式对应空符号 $1\in K_0^M(\kappa)=\mathbb Z$，故 $\partial_v$ 就是原赋值 $v$。

下面证明这两个性质已经唯一决定这个群同态，并说明它不依赖均匀化元。任意 $n$ 阶符号通过 $a_i=u_i\pi^{r_i}$ 与双线性展开，可写为由单位和 $\pi$ 组成的符号的整数线性组合。利用相邻交换的负号，把出现的各个 $\pi$ 移到最后；若出现至少两个 $\pi$，用 $\{\pi,\pi\}=\{\pi,-1\}$ 将这两个均匀化因子替换为一个均匀化因子和一个单位 $-1$，再次通过交换把单位放在前面，重复直到最多只剩一个 $\pi$。故两类 (71.8) 所列符号生成全部群，任何满足这些条件的同态必相同。

若选择另一均匀化元 $\pi'=u\pi$，其中 $u$ 为单位，由 (71.8) 的原映射及双线性，
$$
 \partial_v\{u_1,\ldots,u_{n-1},\pi'\}
 =\partial_v\{u_1,\ldots,u_{n-1},u\}
   +\partial_v\{u_1,\ldots,u_{n-1},\pi\}
 =\{\bar u_1,\ldots,\bar u_{n-1}\}.
$$
全单位符号仍送零。因此原映射已满足换成 $\pi'$ 的两个定义性质，由唯一性两者相同。只有专门化 $s_\pi$ 一般依赖均匀化元。

检查次数二的符号约定：写 $a=u\pi^r,b=w\pi^s$。$(\{\bar u\}+r\epsilon)(\{\bar w\}+s\epsilon)$ 的 $\epsilon$ 系数为
$$
 s\{\bar u\}-r\{\bar w\}+rs\{-1\}\in K_1^M(\kappa).
$$
将群写回乘法记号正是 $(-1)^{rs}\bar u^s\bar w^{-r}$，与 68.5 的温和剩余完全一致。在高阶情形中，多个均匀化元所产生的 $\{-1\}$ 项由 $\epsilon^2=\lambda\epsilon$ 自动记录，不应将这些项简单丢弃。

## 习题

<div data-mb-exercise="ch71-ex01">

证明 $K_*^M(F)$ 中对任意单位 $a,b,c$ 有 $\{a,b,c\}=\{c,a,b\}$，但 $\{a,b,c\}=-\{b,a,c\}$；说明这与分次交换性如何一致。

</div>

<div data-mb-exercise="ch71-ex02">

设 $F$ 带离散赋值，$u,w\in\mathcal O^\times$。利用 (71.8) 求 $\partial_v\{u,\pi,w\}$，并用两个均匀化元的替换公式求 $\partial_v\{u,\pi,\pi\}$。

</div>

<div data-mb-exercise="ch71-ex03">

在 $\mathcal T$ 中证明 $\epsilon^q=\lambda^{q-1}\epsilon$ 对 $q\ge1$ 成立，并据此计算 $\partial_v\{\pi,\pi,\pi\}$。

</div>

<div data-mb-exercise="ch71-ex04">

对 Laurent 域 $F=K((t))$，取 $\pi=t$。证明系数域嵌入 $K_n^M(K)\to K_n^M(F)$ 在每个次数均为单射，并证明此结论在模任何正整数 $m$ 后仍成立。

</div>

<div data-mb-exercise="ch71-ex05">

令 $a=u\pi^r,b=w\pi^s$（$u,w$ 为单位）及另一个单位 $h$。计算 $\partial_v\{a,b,h\}$，注意均匀化元在最后的符号约定所产生的符号。

</div>
