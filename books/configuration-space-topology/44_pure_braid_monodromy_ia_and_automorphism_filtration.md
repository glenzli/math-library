# 第四十四章　纯辫的忘点序列虽是半直积，为什么外层作用不会改变纤维的绕数

第六章证明平面构型逐次忘点时，基本群由自由群和前一层基本群的分裂扩张组成。但半直积本身还不足以计算更深层的非交换信息：真正决定结果的是外层群怎样通过共轭改变纤维中的自由生成元。对于纯辫，因为每个孔最终回到自己的标签位置，纤维的所有成对绕数都保持不变，故这一作用在自由群的阿贝尔化上是恒等。我们将把这种 IA 自同构性质沿下中心级数逐层推进，为下一章精确计算纯辫群的非交换分次秩建立群论工具。

## 44.1 纤维自由群的 IA 作用

固定平面中 $r\ge0$ 个不同标号孔组成的有限集合 $Q$，令

$$
P_{r,n}=\pi_1(F_n(\mathbb C\setminus Q)).
$$

当 $r=0$ 时，简写 $P_n=P_{0,n}$，即平面有序构型的纯辫群。沿用[第六章](06_forgetful_bundles_and_plane_configuration.md)的截面，忘掉最后一个移动点给出

$$
1\longrightarrow F\longrightarrow P_{r,n}
\longrightarrow P_{r,n-1}\longrightarrow1,\qquad
F\cong\operatorname{Free}(r+n-1).
\tag{44.1}
$$

这里 $F$ 表示固定前 $n-1$ 点、最后一点在穿孔平面中移动的基本群。第六章已证明纤维基本群注入总空间，且可取截面给出分裂，故写 $P_{r,n}=F\rtimes B$，其中 $B$ 是前一层群的截面像。分裂的具体选择会影响作用的具体自同构形式，以下将证明一种与选择无关的性质。

在纤维中有 $r+n-1$ 个标号孔：原有 $r$ 个固定孔与基点构型的 $n-1$ 个移动点。围每孔逆时针绕行一次的自由生成元，经阿贝尔化对应独立绕数基。这些绕数并非只在纤维上定义，它们在总构型空间上也有定义：对于最后一个移动点 $z_n$ 以及固定孔 $q_\alpha$，读差向量 $z_n-q_\alpha$ 绕零的绕数；对于旧移动点 $z_i$，读 $z_n-z_i$ 的绕数。差向量始终非零，故对闭路取这些整数确为群同态。

记上述总空间同态为 $W:P_{r,n}\to\mathbb Z^{r+n-1}$。它在 $F$ 上恰是自由群的阿贝尔化映射，与第六章穿孔平面的图模型一致。对任意 $f\in F,b\in P_{r,n}$，因 $F$ 是核，$bfb^{-1}\in F$；由于 $W$ 的靶群交换，

$$
W(bfb^{-1})=W(b)+W(f)-W(b)=W(f).
$$

所以共轭诱导在 $F/[F,F]$ 上的作用是恒等。这不仅适用于截面像 $B$，甚至适用于总群全部元素。

**定义 44.1。** 群 $F$ 的一个自同构若在阿贝尔化 $F/[F,F]$ 上作用为恒等，称为 IA 自同构。若分裂半直积 $G=F\rtimes B$ 中 $B$ 对 $F$ 的共轭作用由 IA 自同构组成，则称此半直积为近直积（almost-direct product）。

由上面绕数计算，(44.1) 是近直积。然而 IA 并不意味着作用本身是恒等。例如自由群 $\operatorname{Free}(a,b)$ 的内自同构 $x\mapsto axa^{-1}$ 在阿贝尔化恒等，却把 $b$ 变为不同的约化词 $aba^{-1}$。因此不能将近直积误写成真正直积。

## 44.2 下中心级数与自同构尺度

对任意群 $G$，记下中心级数为

$$
\gamma_1(G)=G,\qquad \gamma_{j+1}(G)=[\gamma_j(G),G],
$$

其中交换子约定为 $[x,y]=xyx^{-1}y^{-1}$，对子群取交换子生成的子群。下中心级数是特征子群的降链；各商 $\gamma_j/\gamma_{j+1}$ 均为阿贝尔群。下文使用标准群论的交换子权重不等式

$$
[\gamma_i(G),\gamma_j(G)]\subseteq\gamma_{i+j}(G).
\tag{44.2}
$$

这是由三子群交换子引理（Hall–Witt 恒等式的标准推论）和下中心递推得到的基本性质；本章以该群论结论为输入，后面的自同构滤过则从它直接推导。

定义对 $s\ge1$，

$$
\mathcal A_s(F)=
\ker\bigl(\operatorname{Aut}(F)\to
\operatorname{Aut}(F/\gamma_{s+1}(F))\bigr).
\tag{44.3}
$$

这些核良定义，因为 $\gamma_{s+1}$ 是特征子群，且形成降滤过。特别 $\mathcal A_1$ 恰为 IA 自同构群。若 $\varphi\in\mathcal A_s(F)$，则对任意 $x\in F$ 有 $\varphi(x)x^{-1}\in\gamma_{s+1}(F)$。实际上进入更深的下中心级数后，偏差会继续向后移。

**引理 44.2（自同构作用的权重）。** 对 $\varphi\in\mathcal A_s(F)$ 和 $x\in\gamma_j(F)$，有

$$
\boxed{\varphi(x)x^{-1}\in\gamma_{s+j}(F).}
\tag{44.4}
$$

**证明。** 对 $j=1$ 正是定义。设结论对 $j$ 成立，取 $a\in F,b\in\gamma_j(F)$。写 $\varphi(a)=u a,\varphi(b)=v b$，其中 $u\in\gamma_{s+1}(F),v\in\gamma_{s+j}(F)$。在模 $\gamma_{s+j+1}(F)$ 的商群中，由 (44.2) 知 $[u,b]$、$[a,v]$、$[u,v]$ 均为零。又 $[u,[a,b]]$、$[v,[a,b]]$ 的权重至少 $s+j+1$，故在此商中也为零。利用基本交换子恒等式

$$
[xy,z]=x[y,z]x^{-1}[x,z],\qquad
[x,yz]=[x,y]\,y[x,z]y^{-1}
$$

展开，可知 $[ua,vb]$ 与 $[a,b]$ 在该商中完全相同。故 $\varphi([a,b])[a,b]^{-1}\in\gamma_{s+j+1}(F)$。

$\gamma_{j+1}$ 由上述交换子的逆元、乘积生成（以任一交换子顺序均得到同一子群）。如果 $\varphi$ 在给定商中固定这些生成元，也固定它们的逆元和乘积；因此在整个 $\gamma_{j+1}$ 上满足所需偏差界。归纳即完成。$\square$

特别地，所有 IA 自同构诱导在每个阿贝尔分次 $\gamma_j(F)/\gamma_{j+1}(F)$ 上的作用都是恒等，但它们在完整群上的动作仍可能非平凡。

## 44.3 自同构之间的交换子也有权重

**定理 44.3。** 自同构滤过满足

$$
[\mathcal A_r(F),\mathcal A_s(F)]\subseteq\mathcal A_{r+s}(F).
\tag{44.5}
$$

**证明。** 取 $\varphi\in\mathcal A_r,\psi\in\mathcal A_s$，任取 $x\in F$，写 $\varphi(x)=u x,\psi(x)=v x$，其中 $u\in\gamma_{r+1},v\in\gamma_{s+1}$。由 (44.4) 有 $\varphi(v)v^{-1}\in\gamma_{r+s+1}$，$\psi(u)u^{-1}$ 同样在其中。在商 $F/\gamma_{r+s+1}$ 中，

$$
\varphi\psi(x)=\varphi(v)u x=vux,\qquad
\psi\varphi(x)=\psi(u)v x=uvx.
$$

同时 $[u,v]\in\gamma_{r+s+2}\subseteq\gamma_{r+s+1}$，故两结果相同。因为特征子群保证各自同构均下降到该商群，所以其诱导自同构互相交换；其自同构交换子诱导恒等，恰是 $\mathcal A_{r+s}$ 的定义。$\square$

这一性质表示不同层次的自同构偏差不能在取交换子后产生更低的权重；可以把它看成与 (44.2) 相配的自同构版本。

对于任意近直积 $G=F\rtimes B$，共轭作用同态 $\rho:B\to\operatorname{Aut}(F)$ 的像包含于 $\mathcal A_1(F)$。由下中心递推和 (44.5)，可归纳得到

$$
\rho(\gamma_i(B))\subseteq\mathcal A_i(F).
\tag{44.6}
$$

具体来说 $i=1$ 是近直积条件；如果第 $i$ 层成立，对 $\gamma_i(B)$ 与 $B$ 取交换子后，其像落入 $[\mathcal A_i,\mathcal A_1]\subseteq\mathcal A_{i+1}$。因此对任何 $i,j\ge1$，

$$
\boxed{[\gamma_i(B),\gamma_j(F)]\subseteq\gamma_{i+j}(F),}
\tag{44.7}
$$

其中两个子群视为 $G$ 的子群。因为 $b\in\gamma_i(B)$ 共轭作用在 $f\in\gamma_j(F)$ 上的偏差为 $\rho(b)(f)f^{-1}=bfb^{-1}f^{-1}$，(44.4) 就是该包含。这正是下一章所需的跨两层群的交换子控制，而不只是第一层阿贝尔化上的恒等。

## 44.4 具体非平凡但高阶消失的例子

以自由群 $F=\operatorname{Free}(a,b)$ 为例，内自同构 $\varphi=\operatorname{Ad}_a$ 满足 $\varphi(b)b^{-1}=[a,b]\in\gamma_2(F)$，故是 IA。它却不属于 $\mathcal A_2(F)$，因为 $[a,b]\notin\gamma_3(F)$。这一点也可不用自由 Lie 代数知识证明：取群同态到整数上三角三阶幺矩阵群，将 $a,b$ 分别送到

$$
A=\begin{pmatrix}1&1&0\\0&1&0\\0&0&1\end{pmatrix},
\qquad
B=\begin{pmatrix}1&0&0\\0&1&1\\0&0&1\end{pmatrix}.
$$

直接计算其交换子在 $(1,3)$ 位置为一，其余非对角元为零。该矩阵非恒等且位于中心，而全幺矩阵群的交换子群恰包含在这一中心子群中，所以其三阶下中心子群为平凡。任何群同态都把源下中心的对应层送到靶下中心该层，故原 $[a,b]$ 不可能属于 $\gamma_3(F)$。

这个简单例子将 $\mathcal A_1$ 与 $\mathcal A_2$ 明确区分。它说明纯辫中的对孔绕数即使完全保持，仍可能在自由群的下一层交换子中留下真实的作用；因此下章计算秩时只能拆分阿贝尔分次的向量空间，而不能直接假设分次 Lie 括号跨因子均为零。

## 习题

<div data-mb-exercise="ch44-ex01">

**练习 44.1。** 在平面三点有序构型中，固定前两点得到纤维自由群 $F=\operatorname{Free}(2)$。解释纯辫群任意共轭为什么对该纤维的阿贝尔化恒等，并指出为什么这一论证需要有序而非允许交换标签的构型。

</div>

<div data-mb-exercise="ch44-ex02">

**练习 44.2。** 对 $\varphi\in\mathcal A_2(F)$，按 (44.4) 确定其在 $\gamma_3(F)$、$\gamma_4(F)$ 中元素的偏差所在的层次。

</div>

<div data-mb-exercise="ch44-ex03">

**练习 44.3。** 若 $\varphi\in\mathcal A_2(F)$、$\psi\in\mathcal A_3(F)$、$\eta\in\mathcal A_1(F)$，给出 $[\varphi,\psi]$ 与 $[[\varphi,\psi],\eta]$ 所属的最小由定理保证的滤过层；再求后一自同构对 $\gamma_2(F)$ 元素的偏差层。

</div>

<div data-mb-exercise="ch44-ex04">

**练习 44.4。** 直接计算第 44.4 节两个幺矩阵的交换子，核对其非恒等且为中心元素。使用该结果说明 $a$ 的内自同构属于 $\mathcal A_1$ 而不属于 $\mathcal A_2$。

</div>

<div data-mb-exercise="ch44-ex05">

**练习 44.5。** 设近直积 $G=F\rtimes B$，给 $b\in\gamma_3(B)$ 与 $f\in\gamma_2(F)$，求 $[b,f]$ 必然属于的 $F$ 中层次。说明若仅知这是分裂半直积、却没有 IA 假设，为什么这一深层结论不能由分裂本身推出。

</div>

[查看本章题解](SOLUTIONS.md#第四十四章)
