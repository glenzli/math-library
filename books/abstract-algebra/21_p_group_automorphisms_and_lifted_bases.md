# 第二十一章　有限 p 群的自同构与 Frattini 商

有限素数幂阶群的自同构在 Frattini 商上诱导可逆线性变换，但诱导映射未必单射或满射。本章通过有序基的提升证明诱导映射的核为素数幂阶群，并分析两个具有相同商维数而诱导作用不同的群。

## 21.1 自同构在 Frattini 商上的诱导作用

设 $p$ 为素数、$P$ 为有限 $p$-群，$V=P/\Phi(P)$ 为第20章定义的 $\mathbb F_p$-向量空间。因为 $\Phi(P)$ 是特征子群，任何 $\theta\in\operatorname{Aut}(P)$ 都诱导商映射 $u\Phi(P)\mapsto\theta(u)\Phi(P)$，其逆由 $\theta^{-1}$ 诱导。该商自同构保持加法与整数倍，故为 $\mathbb F_p$-线性；取商与自同构复合相容，定义群同态
$$
\rho:\operatorname{Aut}(P)\longrightarrow\operatorname{GL}(V).
\tag{21.1}
$$
以下令 $d=\dim V$。

**定理 21.1（$p$-群自同构作用在 Frattini 商上的核）。** $\ker\rho$ 的阶整除 $|\Phi(P)|^d$，从而 $\ker\rho$ 是 $p$-群。阶与 $p$ 互素的自同构若在 $V$ 上恒等，则它在 $P$ 上也恒等。

**证明。** 固定一组有序基 $(\bar x_1,\ldots,\bar x_d)$，令 $\mathcal L$ 为所有满足 $x_i\Phi(P)=\bar x_i$ 的有序元组 $(x_1,\ldots,x_d)\in P^d$，其大小为 $|\Phi(P)|^d$。令 $K=\ker\rho$。由于 $K$ 在商上逐点恒等，逐坐标作用 $\theta(x_1,\ldots,x_d)=(\theta(x_1),\ldots,\theta(x_d))$ 保持 $\mathcal L$。若 $\theta$ 固定一个元组，则它固定其全部坐标；由 Burnside 基定理，这些元素生成 $P$，故 $\theta=\operatorname{id}_P$。因而每个元组的稳定子平凡，轨道大小均为 $|K|$，轨道划分给出 $|K|\mid|\Phi(P)|^d$。若 $P=1$，基及提升元组为空，集合仅含空元组，$K$ 亦为平凡群，结论仍成立。由于 $|\Phi(P)|$ 为 $p$ 的幂，$K$ 为有限 $p$-群，所以其中任意自同构的阶为 $p$ 的幂；与 $p$ 互素者仅为恒等映射。

设有限 $p'$-群 $A$（即 $p\nmid|A|$）通过群同态 $\eta:A\to\operatorname{Aut}(P)$ 作用于 $P$。其商作用为 $\rho\circ\eta:A\to\operatorname{GL}(V)$。显然 $\ker\eta\subseteq\ker(\rho\eta)$。反之，若 $a$ 属于后一核，则 $\eta(a)\in\ker\rho$，由定理21.1其阶为 $p$ 的幂；另一方面，该阶整除 $a$ 的阶，故与 $p$ 互素。因此 $\eta(a)=\operatorname{id}_P$，即两核相等。于是 $A$ 在 $P$ 上忠实当且仅当在 $V$ 上忠实。该结论不要求 $\rho$ 满射。

## 21.2 有限阿贝尔 p 群的自同构像

**例 21.2（诱导同态非满射的阿贝尔群）。** 设 $P=\langle a\rangle\oplus\langle b\rangle\simeq C_{p^2}\oplus C_p$，其中 $a,b$ 分别为阶 $p^2,p$ 的标准生成元，采用加法记号。每个自同构在商基 $(\bar a,\bar b)$ 下的矩阵具有如下形式
$$
\begin{pmatrix}\bar u&0\\v&z\end{pmatrix},
\qquad \bar u,z\in\mathbb F_p^\times,\quad v\in\mathbb F_p .
\tag{21.2}
$$
这些矩阵均来自原群的自同构，但交换两条基轴的矩阵不在诱导同态的像中。

**计算。** 对加法群 $P=C_{p^2}\oplus C_p$，任一同态的取值在标准生成元上具有如下形式：$a\mapsto ua+vb$，其中 $u$ 取模 $p^2$、$v$ 取模 $p$；而 $p b=0$ 要求 $b$ 的像被 $p$ 零化，故必为 $b\mapsto pwa+zb$，其中 $w,z$ 取模 $p$。反之任取这些系数，$p^2$ 倍第一像及 $p$ 倍第二像均为零，故确定同态。由定理20.1，$\Phi(P)=pP=\langle pa\rangle$，所以该同态在有序商基 $(\bar a,\bar b)$ 下按列坐标记矩阵为 $\begin{pmatrix}\bar u&0\\v&z\end{pmatrix}$。原同态可逆当且仅当此矩阵可逆：必要性显然；充分性由像生成商，从 Burnside 基定理知原同态满射，因 $P$ 有限即双射。故 $\bar u,z\ne0$，而 $v$ 任取。每个这样的矩阵可通过选取 $u$ 的整数提升并令 $w=0$ 实现，像为全部此类下三角可逆矩阵。核要求 $\bar u=1,v=0,z=1$，故 $u$ 恰有 $p$ 种提升、$w$ 任取 $p$ 种，核阶为 $p^2=|\Phi(P)|^2$，达到定理21.1的上界。矩阵中零项的内在原因是 $P[p]=\{x:px=0\}$ 为特征子群，且其在商中的像恰为直线 $\mathbb F_p\bar b$，故任何诱导矩阵必须保持此直线；交换两基轴的可逆矩阵不具有该性质。

## 21.3 有限 Heisenberg 群的自同构

令 $p$ 为奇素数。将第十七章的三个坐标改写为 $v=(a,b)$ 与 $t=c-ab/2$。定义 $\omega(v,w)=v_1w_2-v_2w_1$，群乘法可表示为
$$
(v,t)(w,s)=\bigl(v+w,t+s+\tfrac12\omega(v,w)\bigr).
\tag{21.3}
$$
公式（21.3）也可从第十七章的乘法直接验证：$c$ 的交叉项为 $ab'$，而新坐标减去 $(a+a')(b+b')/2$，所得额外项恰为 $(ab'-a'b)/2$。因 $p$ 为奇素数，$2$ 在 $\mathbb F_p$ 中可逆。双线性给出结合律，单位元为 $(0,0)$、逆元为 $(-v,-t)$，直接计算得交换子 $[(v,t),(w,s)]=(0,\omega(v,w))$。记此群为 $P_{\mathrm H}$，其阶为 $p^3$。由 $\omega(v,v)=0$，归纳得 $(v,t)^j=(jv,jt)$，故每个 $p$ 次幂为1；而每个 $(0,t)$ 均可由 $v=(1,0)$、$w=(0,t)$ 的交换子得到，因此派生子群恰为中心直线（由 $\omega$ 非退化，若与一切 $w$ 交换则 $v=0$）。结合定理20.1，$\Phi(P_{\mathrm H})=\{(0,t):t\in\mathbb F_p\}$，其商自然同构于 $\mathbb F_p^2$。

**定理 21.3（Heisenberg 群的自同构）。** 对 $P_{\mathrm H}$，$\rho$ 满射，存在如下群同态截面
$$
M\longmapsto \bigl[(v,t)\mapsto (Mv,\det(M)t)\bigr].
\tag{21.4}
$$
核由所有 $(v,t)\mapsto(v,t+\ell(v))$ 组成，其中 $\ell:\mathbb F_p^2\to\mathbb F_p$ 为线性函数，故 $|\ker\rho|=p^2$。

**证明。** 对任意 $M\in\operatorname{GL}_2(\mathbb F_p)$，双线性行列式恒等式 $\omega(Mv,Mw)=\det(M)\omega(v,w)$ 确保式（21.4）的映射保持（21.3）的乘法，且 $\det(M)\ne0$ 及 $M$ 可逆保证其逆为对应于 $M^{-1}$ 的映射。复合对应于矩阵复合，且 $\rho$ 将该映射映至 $M$，故它为一个群同态截面，$\rho$ 满射。若 $\theta\in\ker\rho$，则 $\theta(e_i,0)=(e_i,t_i)$（$i=1,2$）。由交换子公式，二者的交换子仍为 $(0,1)$；所以 $\theta$ 固定 $(0,1)$，而它生成整个中心（底域为素域），故逐点固定中心。对任意 $(v,0)$，因商坐标不变，可唯一写成 $\theta(v,0)=(v,\ell(v))$，由 $(v,t)=(v,0)(0,t)$ 及中心上的恒等性得到 $\theta(v,t)=(v,t+\ell(v))$。代入乘法并比较第二坐标，$\omega$ 项相消，恰得到 $\ell(v+w)=\ell(v)+\ell(w)$。故 $\ell$ 为素域 $\mathbb F_p$ 上的线性函数。反之每个线性函数定义的此类映射保持乘法，逆映射由 $-\ell$ 给出且在商上恒等。线性函数由两基向量的值任意确定，恰有 $p^2$ 个，故这就是整个核。

前一例中的限制来自元素的阶，本例中交换子的约束可通过中心坐标的行列式因子满足。两群的 Frattini 商都是二维，仅凭商向量空间维数无法确定原群的自同构作用。

## 习题

[本章习题解答](SOLUTIONS.md#第二十一章)

<div data-mb-exercise="ch21-ex01">

**练习 21.1。** 当 $P=C_{p^n}$、$n\ge1$ 时，计算 $\rho$ 的像和核的阶。何时 $\rho$ 是单射？这里一律使用自然的一维商，不借助关于单位群循环性的结论。

</div>

<div data-mb-exercise="ch21-ex02">

**练习 21.2。** 推广例 21.2：设 $P=C_{p^a}\times C_{p^b}$、$a>b\ge1$。求 $\rho$ 的像、核的阶和 $\operatorname{Aut}(P)$ 的阶，分别标明各整数系数模哪个幂次。

</div>

<div data-mb-exercise="ch21-ex03">

**练习 21.3。** 枚举 $D_8$ 的全部自同构，算出它们对 $D_8/\Phi(D_8)$ 的作用，并求核与像的阶。

</div>

<div data-mb-exercise="ch21-ex04">

**练习 21.4。** 在奇素数 $p$ 的群 $P_{\mathrm H}$ 中，证明（21.3）给出的内自同构恰好组成 $\ker\rho$，并求 $\operatorname{Aut}(P_{\mathrm H})$ 的阶。

</div>

<div data-mb-exercise="ch21-ex05">

**练习 21.5。** 设 $\alpha$ 是有限 $p$-群的自同构，阶为 $q^h$，其中 $q\ne p$ 为素数。证明 $P^\alpha$ 在 $P/\Phi(P)$ 中的像正是诱导线性变换的固定子空间。给一个固定子空间为零、但 $P^\alpha$ 并不平凡的例子。

</div>
