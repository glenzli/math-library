# 第七章　Hopf 理想与群的两种商

在群代数中规定某个群元素等于单位元，当然可以先取一个代数商。但余乘法仍要知道这个新等式：如果被设为零的一项被余乘送成两个都非零的因子，旧公式就不能传到商上。本章先给出怎样检查这些等式，再分别看群代数和函数代数。前者的商来自正规子群，后者的商则是限制到一个不必正规的子群。

## 7.1　保留四种结构以后，反极不再需要单独检查

以下张量积均在域 $k$ 上。双代数态射 $f:H\to K$ 是同时保持乘法、单位、余乘和余单位的线性映射，即它是保幺代数同态，并满足
$$
\Delta_K f=(f\otimes f)\Delta_H,\qquad \varepsilon_K f=\varepsilon_H .
$$
如果 $H,K$ 都已有反极，称保持这些结构且与反极交换的态射为 Hopf 代数态射。

**命题 7.1（反极的相容性自动成立）。** 两个 Hopf 代数之间的任何双代数态射 $f$ 都满足 $f S_H=S_K f$。

**证明。** 在[第二章](02_antipode_convolution.md)的卷积代数 $\operatorname{Hom}_k(H,K)$ 中，单位为 $\eta_K\varepsilon_H$。由于 $f$ 保持乘法和单位，将 $H$ 的两条反极恒等式经 $f$ 作用，得到
$$
(f S_H)*f=\eta_K\varepsilon_H=f*(f S_H).
$$
另一方面，先用 $f$ 保持余乘，把卷积中的两个输入送到 $K$，再用 $K$ 的反极恒等式，得到
$$
(S_K f)*f=\eta_K\varepsilon_K f=\eta_K\varepsilon_H
=f*(S_K f).
$$
所以两者都是 $f$ 在同一个结合代数中的双侧逆，故相等。这里用的是 $f$ 的卷积逆，不是要求 $f$ 本身为同构。

## 7.2　商掉一个理想时，要让张量积也能商掉它

**定义 7.2（Hopf 理想）。** 对 Hopf 代数 $H$，若双边理想 $I$ 满足
$$
\varepsilon(I)=0,\qquad
\Delta(I)\subseteq I\otimes H+H\otimes I,\qquad
S(I)\subseteq I,
\tag{7.1}
$$
称 $I$ 为 Hopf 理想。第二个条件不是要求余乘的两个因子都在 $I$ 中；只要余乘能写成一边至少有一个因子在 $I$ 中的张量之和，两边取商后这些项就全部消失。

**定理 7.3（Hopf 商与态射的核）。** 若 $I$ 是 Hopf 理想，则 $H/I$ 有唯一的 Hopf 结构使自然投影 $\pi:H\to H/I$ 成为 Hopf 态射。任意 Hopf 态射 $f:H\to K$ 的核是 Hopf 理想，其像是 Hopf 子代数，诱导映射 $H/\ker f\to f(H)$ 是 Hopf 同构。

**证明。** 由于 $I$ 是双边理想，乘法和单位可以进入商。余乘规定为 $\Delta_{H/I}(\pi(h))=(\pi\otimes\pi)\Delta_H(h)$，余单位规定为 $\varepsilon_{H/I}(\pi(h))=\varepsilon_H(h)$，反极规定为 $S_{H/I}(\pi(h))=\pi S_H(h)$。式 (7.1) 保证这些式子与代表元无关。各项公理可先在任意原像上应用 $H$ 中的对应恒等式，再分别取商。比如两条余结合的复合在 $\pi(h)$ 处都是将 $H$ 中的三重输出再施加 $\pi^{\otimes3}$，反极两侧的恒等式也是 $\pi$ 作用在原式上的结果。满射性又使任何令 $\pi$ 保结构的商结构都必须采取上述公式。

为证核的断言，记 $I=\ker f$，选一个向量空间补 $W$，使 $H=I\oplus W$。于是 $H\otimes H$ 分为 $I\otimes I,I\otimes W,W\otimes I,W\otimes W$ 四项。$f\otimes f$ 杀掉前三项，在第四项上单射，因为 $f|_W$ 单射（可对其像选向量空间补，得到线性左逆，再取张量）。故
$$
\ker(f\otimes f)=I\otimes H+H\otimes I .
$$
$f$ 保乘法，故 $I$ 是双边理想；由 $f$ 保余乘，$\Delta(I)$ 落在上式的核中；余单位和反极的条件也分别由 $f$ 保余单位、与反极交换得到。像在乘法、单位、余乘、余单位和反极下都保有相应结构，例如 $\Delta_K(f(h))=(f\otimes f)\Delta_H(h)$ 的两因子都在像中，所以它是 Hopf 子代数。最后诱导映射保结构且是向量空间同构，其逆也保结构，故为 Hopf 同构。

**命题 7.4（由少量关系生成 Hopf 理想）。** 设 $I$ 是子集 $T\subseteq H$ 生成的双边理想。若式 (7.1) 的三项条件对 $T$ 中每个元素成立，便对整个 $I$ 成立。特别地，若 $T$ 中都是本原元，或者都是两个群状元之差，则 $I$ 是 Hopf 理想。

**证明。** 对一个生成的项 $a t b$，余单位因是代数同态而给零；余乘是 $\Delta(a)\Delta(t)\Delta(b)$，其中 $I\otimes H+H\otimes I$ 是 $H\otimes H$ 的双边理想；反极为 $S(b)S(t)S(a)$，属于 $I$。线性相加可处理所有项。对本原元，$\Delta(t)=t\otimes1+1\otimes t$、$\varepsilon(t)=0$、$S(t)=-t$。若 $t=g-h$ 是群状元之差，则
$$
\Delta(t)=(g-h)\otimes g+h\otimes(g-h),\qquad
\varepsilon(t)=0,\qquad S(t)=-g^{-1}(g-h)h^{-1}.
$$
两类都满足三项条件。最后一个公式利用群状元的反极就是乘法逆。

## 7.3　群代数的商恰由正规子群给出

沿用[第一章](01_introduction_to_hopf_algebra_theory.md)的约定，对有限群 $G$，以 $[g]$ 表示 $g$ 在群代数 $kG$ 中的基元。

**定理 7.5（群代数的 Hopf 理想）。** $kG$ 的 Hopf 理想与 $G$ 的正规子群一一对应。对应于 $N\lhd G$ 的 Hopf 理想是由 $[n]-[1_G]$（$n\in N$）生成的双边理想，而商是 $k(G/N)$。

**证明。** 对正规子群 $N$，群商诱导 $kG\to k(G/N)$，它按群基元的 Hopf 公式逐项保结构。其核由同一陪集内的差 $[g]-[h]$ 线性张成：一个组合在商中为零，恰意味着每个陪集内的系数和是零，分别用各陪集的一个代表即可将该组合写成这些差。若 $g,h$ 在同一陪集，则 $gh^{-1}\in N$，且 $[g]-[h]=([gh^{-1}]-[1_G])[h]$，因此核正是所称的理想。

反过来，给定 Hopf 理想 $I$，由定理 7.3 取 $Q=kG/I$。所有 $[g]$ 的像是群状元，它们组成从 $G$ 到群 $G(Q)$ 的一个群同态的像。取这个群同态的核 $N$，则 $N$ 正规；不同的 $G/N$ 陪集在 $Q$ 中给出互不相同的群状元。由[第三章](03_grouplike_and_primitive_elements.md)定理 3.3，这些不同的群状元线性无关，又因 $kG\to Q$ 满射，它们张成 $Q$。所以诱导的 $k(G/N)\to Q$ 是同构，而 $I$ 是刚才算出的核。最后 $N$ 可从 $I$ 由条件 $[n]-[1_G]\in I$ 读出，故该对应一一。整个证明不要求 $|G|$ 在 $k$ 中可逆。

## 7.4　函数代数则限制到任意子群

**命题 7.6（函数代数的 Hopf 理想）。** 令 $G$ 为有限群。在 $k^G$ 中，Hopf 理想恰是
$$
I_L=\{f\in k^G:f|_L=0\}
$$
其中 $L$ 遍历 $G$ 的全部子群，商为 $k^L$，自然商映射是函数限制。

**证明。** 作为逐点乘法代数，$k^G$ 的任何理想都形如 $I_L$，其中 $L$ 起初只是一个子集。确实，记 $\delta_g$ 为点 $g$ 的指示函数。若某个理想元素 $f$ 在 $g$ 处不为零，则 $\delta_g=f(g)^{-1}f\delta_g$ 属于理想。反过来连接所有这类点的指示函数就张成理想，所以取其余各点组成 $L$。

若 $I_L$ 是 Hopf 理想，$\varepsilon(f)=f(1_G)$ 对所有 $f\in I_L$ 为零，故 $1_G\in L$。由 $S(f)(a)=f(a^{-1})$，条件 $S(I_L)\subseteq I_L$ 保证对 $a\in L$ 有 $a^{-1}\in L$。若 $a,b\in L$，每个 $I_L\otimes k^G+k^G\otimes I_L$ 的元素在 $(a,b)$ 处取零；所以对 $f\in I_L$ 有 $0=\Delta(f)(a,b)=f(ab)$，迫使 $ab\in L$。故 $L$ 是子群。反过来，若 $L$ 是子群，函数限制逐点保乘法和单位，并由 $L$ 对乘法和逆封闭而保余乘及反极，同时保在单位处取值。它是满射，故其核 $I_L$ 是 Hopf 理想，商就是 $k^L$。

正规性的差别来自商映射的方向：群代数的商把群元素认成陪集，而函数代数的商是把定义域缩到子群，并不在 $G$ 中认同陪集。

## 7.5 子代数的指标和陪集余代数

任一子群 $L\le G$ 都有陪集集，只有在正规时，代表元的乘积才给陪集定义群运算。在群代数里，也可以先把属于同一个陪集的基元认成一个向量，再检查余乘和乘法各能走多远。对一般的有限维 Hopf 代数，向量空间的维数还可由子代数的维数算出。

**外部输入 7.7（Nichols–Zoeller 自由定理）。** 设 $H$ 是域 $k$ 上的有限维 Hopf 代数，$K\subseteq H$ 为 Hopf 子代数。通过乘法令 $H$ 成为 $K$ 的左模或右模，两种模都自由。本节只调用右模自由性。定理的证明见 [W. D. Nichols 与 M. B. Zoeller，*A Hopf Algebra Freeness Theorem*，American Journal of Mathematics 111（1989），381–385 页](https://www.jstor.org/stable/2374514)。

记 $K^+=\ker(\varepsilon_H|_K)$，它是 $K$ 的余单位的核。在 $H$ 中令 $HK^+$ 为所有 $hz$（$h\in H,\ z\in K^+$）的线性张成。

**命题 7.8（指标与商余代数）。** 在外部输入 7.7 的假设下，$\dim_k K$ 整除 $\dim_k H$。子空间 $HK^+$ 是左理想，商向量空间 $Q=H/HK^+$ 有诱导的余乘、余单位与左 $H$ 作用，且
$$
\dim_k Q=\frac{\dim_k H}{\dim_k K}.
$$
记 $q:H\to Q$ 为投影，则结构由
$$
\Delta_Qq(h)=(q\otimes q)\Delta_H(h),\qquad
\varepsilon_Qq(h)=\varepsilon_H(h),\qquad
a\cdot q(h)=q(ah)
$$
给出。若用 Sweedler 记号写 $\Delta_H(a)=\sum a_{(1)}\otimes a_{(2)}$、$\Delta_Q(u)=\sum u_{(1)}\otimes u_{(2)}$，则左作用还满足
$$
\Delta_Q(a\cdot u)=\sum(a_{(1)}\cdot u_{(1)})\otimes(a_{(2)}\cdot u_{(2)}),
\qquad
\varepsilon_Q(a\cdot u)=\varepsilon_H(a)\varepsilon_Q(u).
$$

**证明。** 取自由右 $K$ 模的一组基 $h_1,\ldots,h_r$，则 $H=\bigoplus_i h_iK$。余单位把 $K$ 映满 $k$，因为 $\varepsilon_H(1)=1$，故 $K/K^+$ 是一维的。$K^+$ 是 $K$ 的双边理想，所以 $HK^+=\bigoplus_i h_iK^+$。每项 $h_iK/h_iK^+$ 都是一维，因而 $\dim_k H=r\dim_k K$，且 $\dim_k Q=r$。

左乘保持 $HK^+$，所以 $a\cdot q(h)$ 良定义。$H$ 的结合律与单位元给出左模公理。对 $z\in K^+$，有 $\Delta_H(z)\in K\otimes K$。在分解 $K=k1\oplus K^+$ 下，该余乘的 $k1\otimes k1$ 分量为零，因为 $(\varepsilon_H\otimes\varepsilon_H)\Delta_H(z)=\varepsilon_H(z)=0$。因此
$$
\Delta_H(z)\in K^+\otimes K+K\otimes K^+.
$$
将 $\Delta_H(h)$ 左乘到这两个张量项上，得到 $\Delta_H(hz)\in HK^+\otimes H+H\otimes HK^+$。同时 $\varepsilon_H(hz)=0$。这使余乘与余单位都能取商。余结合与余单位恒等式由在任意原像上计算再施加投影得到。对 $u=q(h)$，将 $\Delta_H(ah)=\Delta_H(a)\Delta_H(h)$ 逐项投影，便得到左作用与余乘的相容式。余单位的相容式由 $\varepsilon_H$ 保持乘法得到。

由第三章，有限维 $H$ 中互异的群状元线性无关，所以群 $G(H)$ 有限，且它们张成的 Hopf 子代数同构于 $kG(H)$。把它代作 $K$，便得到 $|G(H)|$ 整除 $\dim_kH$。

**例题 7.9（不正规时仍有陪集余代数）。** 取 $H=kS_3$ 和 $K=kL$，其中 $L=\{1_G,(12)\}$ 是练习 7.2 的子群。求商 $H/HK^+$ 的基和余乘，检查乘法是否能沿同一个投影进入商。

**解。** $K^+$ 由 $[(12)]-[1_G]$ 张成，故 $HK^+$ 由同一左陪集 $gL$ 中的基元差张成。以单个基元代表每个陪集，得到三个向量构成的商基 $q([g])$。各基元余乘后都是自己与自己的张量，余单位均为 $1$，左群作用把陪集 $gL$ 送到 $agL$。令 $s=(12)$、$b=(123)$，有 $[s]-[1_G]\in HK^+$，但
$$
q\bigl(([s]-[1_G])[b]\bigr)=q([sb])-q([b])\ne0,
$$
因为 $b^{-1}sb\notin L$，所以 $sbL\ne bL$。这说明该左理想不是右理想。若投影还要保乘法，右乘任意元素都应保持它的核，与这个计算冲突。对正规子群，定理 7.5 的群商正好给出了还保乘法的情形。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 在 $H=k[t]$ 上取 $t$ 本原。对 $m\ge1$，判定 $(t^m)$ 在特征零或特征 $p>0$ 时何时是 Hopf 理想。用余乘中间项判断，而不是只检查余单位与反极。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 令 $G=S_3$、$L=\{1_G,(12)\}$。证明 $L$ 不是正规子群，写出限制映射 $k^G\to k^L$ 的核及维数。用第一章的自然配对求限制映射的线性转置，并解释它为什么不要求 $L$ 正规。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 令 $G=\langle g:g^6=1_G\rangle$。在 $kG$ 中取由 $[g^2]-[g^5]$ 生成的双边理想 $I$。求正规子群、商 Hopf 代数及一组商基。比较特征零和特征 $3$ 的答案。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** 设 $H$ 是有限维 Hopf 代数，$H^*$ 按自然配对转置其结构。对 Hopf 理想 $I$，证明 $(H/I)^*$ 通过投影的转置识别为 $H^*$ 中的 Hopf 子代数 $I^\perp=\{\varphi:\varphi(I)=0\}$。反过来，证明给定 $H^*$ 中的 Hopf 子代数 $B$，它在 $H$ 中的零化子是 Hopf 理想。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5。** 令 $H=k[x,y]$，令 $x,y$ 都本原。证明理想 $(xy)$ 在余单位下为零且由反极保持，却不是 Hopf 理想。说明为什么一般不能仅靠代数关系 $xy=0$ 来保留原来的本原余乘公式。

</div>

<div data-mb-exercise="ch07-ex06">

**练习 7.6。** 设有限维 Hopf 代数 $H$ 有维数 $12$，且 $K\subseteq H$ 是四维的 Hopf 子代数。计算 $HK^+$ 与 $H/HK^+$ 的维数。问 $K$ 能否含三维 Hopf 子代数，以及 $H$ 能否含乘法阶为五的群状元。分别指出维数整除用在哪个子代数上。

</div>

<div data-mb-exercise="ch07-ex07">

**练习 7.7。** 设 $\dim_k H=p$ 是素数，且 $H$ 有一个不同于 $1$ 的群状元。证明 $H$ 是阶为 $p$ 的循环群的群代数。说明论证中哪些步骤只用到了 Hopf 结构与维数。

</div>
