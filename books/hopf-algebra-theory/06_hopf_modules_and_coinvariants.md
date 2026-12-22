# 第六章　Hopf 模及其余不变元分解

在群代数上，若一项带有标签 $g$，而右乘 $h$ 会把标签改成 $gh$，那么右乘 $g^{-1}$ 就能把它搬回单位标签。整份向量空间由单位标签部分和所有群元素重建。一般 Hopf 代数的余作用并不总能拆成群标签，但反极仍能做相似的工作：它先把余作用中的代数输出反转，再用右作用把这份输出消掉。本章会写出由此得到的投影及其逆向分解。

## 6.1　反极也颠倒余乘的两个输出

以下 $H$ 为任意 Hopf 代数，余乘、余单位、反极分别记为 $\Delta,\varepsilon,S$。对 $h\in H$，以 $\sum h_{(1)}\otimes h_{(2)}$ 记余乘；迭代余乘中圆括号内的数字从左到右编号，不记录采用哪一种加括号方式，因为余结合律保证一致。令 $\operatorname{flip}(a\otimes b)=b\otimes a$。

**命题 6.1（反极的反余乘法性）。** 有
$$
\Delta S=(S\otimes S)\operatorname{flip}\Delta,\qquad
\varepsilon S=\varepsilon.
$$
这里不要求 $H$ 有限维，也没有预设 $S$ 可逆。

**证明。** 在 $\operatorname{Hom}_k(H,H\otimes H)$ 中取卷积，目标的乘法是 $(a\otimes b)(c\otimes d)=ac\otimes bd$。把 $\Delta$ 本身看作这个卷积代数中的元素。由于 $\Delta$ 保乘法，$\Delta\circ S$ 从两侧与 $\Delta$ 卷积的结果均为 $h\mapsto\varepsilon(h)(1\otimes1)$：例如一侧的值是 $\Delta(\sum S(h_{(1)})h_{(2)})$，用反极等式立即得到卷积单位。

再取 $U=(S\otimes S)\operatorname{flip}\Delta$。两种卷积次序分别给出
$$
\begin{aligned}
(U*\Delta)(h)&=\sum S(h_{(2)})h_{(3)}\otimes S(h_{(1)})h_{(4)},\\
(\Delta*U)(h)&=\sum h_{(1)}S(h_{(4)})\otimes h_{(2)}S(h_{(3)}).
\end{aligned}
$$
可把四重输出的中间两个位置看作同一项的一次余乘：先得到三重输出，再拆中间一槽。第一式在中间两项用 $\sum S(x_{(1)})x_{(2)}=\varepsilon(x)1$，再用余单位把中间一槽移去，就剩 $\sum 1\otimes S(h_{(1)})h_{(2)}=\varepsilon(h)(1\otimes1)$。第二式用另一边的反极等式消去中间两项，同样得到 $\sum h_{(1)}S(h_{(2)})\otimes1=\varepsilon(h)(1\otimes1)$。因此 $U$ 也是 $\Delta$ 的卷积逆，由逆的唯一性得到 $\Delta S=U$。

最后在 $\operatorname{Hom}_k(H,k)$ 的卷积中，$\varepsilon$ 是单位，而
$$
((\varepsilon\circ S)*\varepsilon)(h)=\varepsilon\!\left(\sum S(h_{(1)})h_{(2)}\right)=\varepsilon(h).
$$
所以 $\varepsilon\circ S=\varepsilon$。

## 6.2　把右作用和右余作用放在同一个空间中

**定义 6.2（右 Hopf 模）。** 一个右 Hopf 模 $M$ 同时是右 $H$ 模和右 $H$ 余模。将作用写为 $m\cdot h$，余作用沿用[第五章](05_comodules_matrix_coefficients_and_dual_actions.md)的尖括号位置记号，要求
$$
\rho_M(m\cdot h)=
\sum (m_{\langle0\rangle}\cdot h_{(1)})\otimes m_{\langle1\rangle}h_{(2)}.
$$
一个 Hopf 模映射同时保持右作用与右余作用。称满足 $\rho_M(m)=m\otimes1$ 的 $m$ 为**余不变元**；它们组成子空间 $M^{\operatorname{co}H}$。

在相容式中，$m$ 的尖括号表示余模及其后续余代数输出，$h$ 的圆括号表示 $H$ 内部的余乘输出。两个独立的展开相乘时，位置 $0$ 用的是 $M$ 上的作用，而右槽用的是 $H$ 的乘法；不要在二者之间交换次序。

**例题 6.3（标准的两种结构）。** 给定向量空间 $V$，在 $V\otimes H$ 上取
$$
(v\otimes a)\cdot h=v\otimes ah,\qquad
\rho(v\otimes a)=\sum(v\otimes a_{(1)})\otimes a_{(2)}.
$$
第一式给右模结构，第二式给右余模结构（直接使用 $\Delta$ 的两条余代数公理）。相容性是 $\Delta(ah)=\Delta(a)\Delta(h)$，所以这是 Hopf 模。其余不变元恰为 $V\otimes k1$：若 $z\in V\otimes H$ 满足 $\rho(z)=z\otimes1$，在三槽中的中间 $H$ 槽用 $\varepsilon$，由余单位公理得 $z=((\operatorname{id}_V\otimes\varepsilon)z)\otimes1$。反过来余乘的单位公式 $\Delta(1)=1\otimes1$ 保证这些向量余不变。

## 6.3　把任意向量投到余不变部分

**引理 6.4（反极投影）。** 对右 Hopf 模 $M$，令
$$
P(m)=\sum m_{\langle0\rangle}\cdot S(m_{\langle1\rangle}).
$$
则 $P(M)\subseteq M^{\operatorname{co}H}$，且 $P$ 在 $M^{\operatorname{co}H}$ 上是恒等。另有
$$
P(m\cdot h)=P(m)\,\varepsilon(h).
$$
最后一式是关于系数的等式，通常不表示 $P:M\to M$ 是 $H$ 模映射。

**证明。** 由作用与余作用的相容性，拆开每个 $m_{\langle0\rangle}\cdot S(m_{\langle1\rangle})$；再用命题 6.1 和余结合律，可用四个位置表示为
$$
\rho_M(P(m))
=\sum (m_{\langle0\rangle}\cdot S(m_{\langle3\rangle}))
\otimes m_{\langle1\rangle}S(m_{\langle2\rangle}).
$$
具体地，原来要对 $m_{\langle0\rangle}$ 再取一次余作用，并对 $S(m_{\langle1\rangle})$ 取余乘。命题 6.1 使后者的两个输出逆序，故最右的代数位置进到作用槽，而中间两个代数位置相乘。在 $H$ 中有
$$
\sum h_{(1)}S(h_{(2)})\otimes h_{(3)}=1\otimes h:
$$
把前两个输出看成某项的余乘，用右反极等式消去，再用余单位还原剩余项。换槽并对原来的末槽施加 $S$，给出 $\sum S(h_{(3)})\otimes h_{(1)}S(h_{(2)})=S(h)\otimes1$。把这式作用到 $\rho_M(m)$ 的 $H$ 输出，便将上面的 $\rho_M(P(m))$ 化为 $P(m)\otimes1$。若 $m$ 原本是余不变元，则 $P(m)=m\cdot S(1)=m$。

为证最后一式，再用相容性与第二章命题 2.10 的反乘法性：
$$
P(m\cdot h)=\sum (m_{\langle0\rangle}\cdot h_{(1)})\cdot S(m_{\langle1\rangle}h_{(2)})
=\sum m_{\langle0\rangle}\cdot\bigl(h_{(1)}S(h_{(2)})S(m_{\langle1\rangle})\bigr).
$$
消去中间的 $h_{(1)}S(h_{(2)})$ 得 $P(m)\varepsilon(h)$。

## 6.4　Hopf 模的基本定理

**定理 6.5（右 Hopf 模的余不变元分解）。** 对每个右 Hopf 模 $M$，赋予 $M^{\operatorname{co}H}\otimes H$ 以例题 6.3 的两种结构，则
$$
\Phi:M^{\operatorname{co}H}\otimes H\longrightarrow M,\qquad v\otimes h\longmapsto v\cdot h
$$
是 Hopf 模同构。其逆为
$$
\Psi(m)=\sum P(m_{\langle0\rangle})\otimes m_{\langle1\rangle}.
$$

**证明。** $\Phi$ 保右作用，因为 $M$ 的作用满足结合性。若 $v$ 余不变，相容性给出
$$
\rho_M(v\cdot h)=\sum (v\cdot h_{(1)})\otimes h_{(2)},
$$
恰是先对 $v\otimes h$ 取余作用再将 $\Phi$ 施加于向量槽，因此 $\Phi$ 也保余作用。$\Psi$ 的像在给定张量积中由引理 6.4 保证。利用余结合律，得到
$$
\Phi\Psi(m)=\sum m_{\langle0\rangle}\cdot
\bigl(S(m_{\langle1\rangle})m_{\langle2\rangle}\bigr)=m.
$$
最后一步先用左反极等式，再用余模的余单位公理。反过来，由 $v$ 余不变及引理 6.4，
$$
\Psi\Phi(v\otimes h)=\sum P(v\cdot h_{(1)})\otimes h_{(2)}
=\sum v\,\varepsilon(h_{(1)})\otimes h_{(2)}=v\otimes h.
$$
因此 $\Phi$ 为双射，其逆 $\Psi$ 自动保持两种结构：将 $\Phi$ 保结构的等式在适当各槽复合 $\Psi$，即可得到 $\Psi$ 保结构的等式。整个证明只用有限张量和与反极公理，没有有限维或反极双射的假设。

**例题 6.6（回到群标签）。** 对 $H=k[G]$，第五章例题 5.2 把右余作用识别为分次 $M=\bigoplus_{g\in G}M_g$。相容性给出若 $m_g\in M_g$，则 $\rho(m_g\cdot h)=(m_g\cdot h)\otimes gh$ 对每个 $h\in G$ 成立。因此 $M^{\operatorname{co}H}=M_e$，而 $P(m_g)=m_g\cdot g^{-1}$。这个向量确实在 $M_e$，并且
$$
\Psi(m_g)=(m_g\cdot g^{-1})\otimes g.
$$
再使右边的 $g$ 作用回去，就给回 $m_g$。一般反极投影对应的正是这里把一个向量搬回单位标签的步骤。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1。** 对 $H=k^{S_3}$，用 $\Delta(f)(a,b)=f(ab)$ 和 $S(f)(a)=f(a^{-1})$ 直接核对命题 6.1 的第一条公式。再取两个不交换的群元素与一个点函数，说明去掉 $\operatorname{flip}$ 后等式可能失败。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2。** 设 $W$ 带有群 $G$ 的右表示，记其算子为 $T_g$，即 $T_e=\operatorname{id}$、$T_{gh}=T_h T_g$。在 $M=W\otimes k[G]$ 上取
$$
(w\otimes g)\cdot h=T_h(w)\otimes gh,\qquad
\rho(w\otimes g)=(w\otimes g)\otimes g.
$$
验证这是右 Hopf 模，找出其余不变元，并写出定理 6.5 的两个互逆映射在群元素基上的值。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3。** 取本原元 $x$ 所生成的多项式 Hopf 代数 $H=k[x]$，把 $H$ 自己作为右 Hopf 模，作用是乘法、余作用是 $\Delta$。用二项式展开直接计算 $P(x^n)$ 与 $\Psi(x^n)$。结果在正特征中是否改变？

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4。** 对向量空间 $U,V$，为 $U\otimes H,V\otimes H$ 赋例题 6.3 的结构。证明它们之间的 Hopf 模映射恰为 $f\otimes\operatorname{id}_H$，其中 $f:U\to V$ 是任意线性映射。对两个一般右 Hopf 模，这如何转化为其余不变子空间之间的映射？

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5。** 取第四章练习 4.2 的双代数 $B=k[t]$，其中 $\Delta(t)=t\otimes t,\ \varepsilon(t)=1$。在 $M=B$ 上取右正则作用，却把余作用改成 $\rho(t^n)=t^n\otimes t^{n+1}$。验证余作用及定义 6.2 中的相容式，计算 $M^{\operatorname{co}B}$。说明若没有反极，为什么不能仅凭相容式得到定理 6.5 的结论。

</div>
