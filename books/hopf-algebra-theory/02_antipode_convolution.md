# 第二章　卷积单位与反极映射

在群里，元素和自己的逆相乘，得到单位元。可是一旦把群元素当作一组基，线性延拓的“取逆”还是什么意义下的逆呢？先在有理数域上试一试。取群中两个不同的元素 $a,b$，单位元记为 $e$。把 $a+b$ 送到 $a^{-1}+b^{-1}$，再把这两个和相乘，得到
$$
(a+b)(a^{-1}+b^{-1})=2e+ab^{-1}+ba^{-1}.
$$
如果只是把 $aa^{-1}=e$ 和 $bb^{-1}=e$ 线性相加，结果应当是 $2e$，不会有那两个交叉项。问题不在于取逆不能线性延拓，而在于直接相乘把原本不该配对的项也配在了一起。怎样让 $a$ 只和自己的逆配对，让 $b$ 也一样，同时保留线性？第一章的余乘法能先安排好配对。由此得到的新乘法，其对象不是群代数的两个元素，而是两张线性映射。

## 2.1 卷积：先拆分，再相乘

以下 $k$ 是任意域，张量积均取在 $k$ 上。三重张量积按自然识别省去括号；含有因子 $k$ 的张量积可用标量乘法识别。

**定义 2.1（卷积）。** 设 $C$ 是 $k$ 上余结合、有余单位的余代数，余乘法为 $\Delta_C:C\to C\otimes C$，余单位为 $\varepsilon_C:C\to k$。设 $A$ 是 $k$ 上结合、有单位的代数，乘法为 $m_A:A\otimes A\to A$，单位映射为 $\eta_A:k\to A$，其中 $\eta_A(\lambda)=\lambda1_A$。对任意 $f,g\in\operatorname{Hom}_k(C,A)$，定义它们的**卷积**为
$$
f*g=m_A\circ(f\otimes g)\circ\Delta_C:C\longrightarrow A.
$$

若把 $\Delta_C(c)$ 写成有限和 $\sum_i p_i\otimes q_i$，就有
$$
(f*g)(c)=\sum_i f(p_i)g(q_i).
$$
每一项只在自己的左右分量之间配对，不和其他项交叉相乘。同一个张量可以有不同的写法，但所得结果相同，因为 $f\otimes g$ 和 $m_A$ 都是定义在整个张量空间上的线性映射。这里并不需要在 $C$ 中做乘法；真正相乘的是 $A$ 中的两个值。

**命题 2.2（卷积的结合律与单位）。** 设 $C$ 是域 $k$ 上余结合、有余单位的余代数，$A$ 是 $k$ 上结合、有单位的代数。定义 2.1 的卷积是 $\operatorname{Hom}_k(C,A)$ 上的双线性结合乘法，其双侧单位为
$$
u_{C,A}=\eta_A\circ\varepsilon_C,\qquad
u_{C,A}(c)=\varepsilon_C(c)1_A.
$$

**证明。** 张量积 $f\otimes g$ 对两张映射分别是线性的：在纯张量上，这就是对每个分量使用线性，再由纯张量张成整个空间。与固定的 $\Delta_C$ 和 $m_A$ 复合保留这一性质，故卷积是双线性的。

对任意 $f,g,h:C\to A$，记
$$
D_L=(\Delta_C\otimes\operatorname{id}_C)\circ\Delta_C,\qquad
D_R=(\operatorname{id}_C\otimes\Delta_C)\circ\Delta_C.
$$
把两种括号下的卷积按定义 2.1 展开，得
$$
\begin{aligned}
(f*g)*h
 &=m_A\circ(m_A\otimes\operatorname{id}_A)
   \circ(f\otimes g\otimes h)\circ D_L,\\
f*(g*h)
 &=m_A\circ(\operatorname{id}_A\otimes m_A)
   \circ(f\otimes g\otimes h)\circ D_R.
\end{aligned}
$$
余结合律给出 $D_L=D_R$。末端的两种乘法在纯张量 $a\otimes b\otimes d$ 上分别给出 $(ab)d$ 和 $a(bd)$，由 $A$ 的结合律相等。纯张量张成 $A^{\otimes 3}$，所以两种复合相等。

再取 $\Delta_C(c)=\sum_i p_i\otimes q_i$。两条余单位恒等式分别给出 $\sum_i\varepsilon_C(p_i)q_i=c$ 和 $\sum_i p_i\varepsilon_C(q_i)=c$。简记 $u=u_{C,A}$，则
$$
\begin{aligned}
(u*f)(c)&=\sum_i\varepsilon_C(p_i)f(q_i)=f(c),\\
(f*u)(c)&=\sum_i f(p_i)\varepsilon_C(q_i)=f(c).
\end{aligned}
$$
这里用到了 $1_A$ 的左右单位性质和 $f$ 的线性。若另有一个双侧单位 $v$，则 $v*u$ 一方面等于 $v$，另一方面等于 $u$，故单位唯一。

**例 2.3（在基上像逐点乘法，在整个空间上却不是）。** 设 $k$ 为任意域，$G=\{e,s\}$ 是二阶群。取第一章群代数 $C=kG$ 的余代数结构，即对 $g\in G$ 有 $\Delta_C(g)=g\otimes g$、$\varepsilon_C(g)=1$。令 $P,Q:C\to k$ 为线性映射，其基上取值为
$$
P(e)=Q(s)=1,\qquad P(s)=Q(e)=0.
$$
求 $P*Q$，并与函数 $c\mapsto P(c)Q(c)$ 比较。

**解。** 由定义 2.1，$(P*Q)(e)=P(e)Q(e)=0$，$(P*Q)(s)=P(s)Q(s)=0$。卷积是线性映射，故 $P*Q=0$。但在 $e+s$ 处，直接相乘得到 $P(e+s)Q(e+s)=1$。这个逐点乘积虽然在两个基向量上与卷积一致，却不是线性映射。命题 2.2 给出的卷积单位在本例中是 $\varepsilon_C=P+Q$；它在两个基向量上都取 $1$，但不是整个空间上的常值函数。

## 2.2 恒等映射的卷积逆

回到开头的求逆问题。一侧使用原来的群元素，在线性映射的语言里，这一侧就是恒等映射。另一侧该选哪张映射，要看二者能否卷积成单位。这里取同一个空间负责拆分输入和相乘输出，正好用到双代数的两套结构。

**定义 2.4（反极映射）。** 设 $H$ 是域 $k$ 上的双代数：它既是结合、有单位的代数，也是余结合、有余单位的余代数，且 $\Delta_H:H\to H\otimes H$ 与 $\varepsilon_H:H\to k$ 都是保单位的代数同态。这里 $H\otimes H$ 的乘法在纯张量上为 $(a\otimes b)(c\otimes d)=ac\otimes bd$。

若线性映射 $S:H\to H$ 满足
$$
S*\operatorname{id}_H=u_{H,H}=\operatorname{id}_H*S,
$$
就称 $S$ 为 $H$ 的**反极映射**。也就是说，须同时有
$$
m_H\circ(S\otimes\operatorname{id}_H)\circ\Delta_H
=\eta_H\circ\varepsilon_H
=m_H\circ(\operatorname{id}_H\otimes S)\circ\Delta_H.
$$
具有反极映射的双代数称为 **Hopf 代数**。

**命题 2.5（反极映射的唯一性）。** 设 $H$ 是域 $k$ 上的双代数。若线性映射 $L,R:H\to H$ 分别满足 $L*\operatorname{id}_H=u_{H,H}$ 和 $\operatorname{id}_H*R=u_{H,H}$，则 $L=R$，这个共同的映射是 $H$ 的反极映射。特别地，$H$ 至多有一个反极映射。

**证明。** $H$ 的余代数结构和代数结构满足命题 2.2 的条件，故在 $\operatorname{Hom}_k(H,H)$ 中可以使用卷积的结合律和双侧单位。简记 $u=u_{H,H}$，有
$$
L=L*u=L*(\operatorname{id}_H*R)
  =(L*\operatorname{id}_H)*R=u*R=R.
$$
因此这个映射同时满足定义 2.4 的两条等式。若有两张反极映射，可以分别取作 $L$ 和 $R$，所以二者相等。

唯一性并不保证存在。若某个 $h\in H$ 满足 $\Delta_H(h)=h\otimes h$ 且 $\varepsilon_H(h)=1$，反极等式就要求 $S(h)h=hS(h)=1_H$。这种元素一旦没有乘法逆元，就不可能有反极。

**反例 2.6（双代数不一定有反极）。** 对任意域 $k$，代数 $B=k[t]/(t^2-t)$ 可赋予双代数结构，但下面给出的结构没有反极。记 $p$ 为 $t$ 的像，由多项式除法，$1,p$ 是 $B$ 的一组基，且 $p^2=p$。令 $\Delta_B$ 和 $\varepsilon_B$ 为保单位代数同态，满足
$$
\Delta_B(p)=p\otimes p,\qquad \varepsilon_B(p)=1.
$$
这两个代入规则都尊重关系 $p^2=p$，因为 $p\otimes p$ 和 $1\in k$ 的平方各自等于自身。对每个 $q\in\{1,p\}$，两种次序的拆分都给出 $q\otimes q\otimes q$，而在任意一侧取余单位都给回 $q$。这些等式在基上成立，因而 $B$ 满足双代数公理。

若 $S$ 是反极，由定义 2.4 应有 $S(p)p=1$。但无论 $S(p)=a1+bp$ 中的 $a,b\in k$ 怎样选，$S(p)p=(a+b)p$ 都在 $kp$ 中，不可能等于基向量 $1$。所以反极不存在。

## 2.3 同一个群，两种反极公式

**例 2.7（在群代数里读反极）。** 设 $k$ 为任意域，$G$ 为有限群。第一章命题 1.2 已给出 $S_{kG}(g)=g^{-1}$，线性延拓到群代数 $kG$。为了读出区别，取任意 $h=\sum_g a_g g$，把 $\Delta(h)=\sum_g a_g(g\otimes g)$ 代入卷积：
$$
(S_{kG}*\operatorname{id})(h)=\left(\sum_g a_g\right)e.
$$
一般乘积 $S_{kG}(h)h$ 则含有来自不同下标的项。上式用的是两张映射的卷积，不是对单个元素求乘法逆。

**例 2.8（在函数代数里读反极）。** 在命题 1.3 的函数代数 $k^G$ 中，第一章已给出 $S_{k^G}(f)(x)=f(x^{-1})$。同一双代数的卷积单位作用为 $u_{k^G,k^G}(f)=f(e)\mathbf1$。两张映射切勿混淆：对 $g\ne e$，前者把 $\delta_g$ 送到 $\delta_{g^{-1}}$，后者把它送到零函数；对 $\delta_e$，前者固定它，后者把它送到常值 $1$。第一章命题 1.4 说明两种反极在配对 $\langle g,f\rangle=f(g)$ 下互为转置。

## 2.4 在非交换群中检查次序

在交换群里，即使把两个因子的次序写反，也可能得到正确的值。要检查公式的方向，最好挑一对乘积确实不同的元素。

**例 2.9（用 $S_3$ 区分两个方向）。** 设 $G=S_3$，$k$ 是任意域。置换乘法按从右到左作用，取 $a=(12)$、$b=(23)$。用例 2.7 和例 2.8 的反极，分别检查群代数中的乘积次序，以及函数代数中余乘法的两个变量次序。

**解。** $ab$ 把 $1$ 送到 $2$，把 $2$ 送到 $3$，再把 $3$ 送回 $1$，故 $ab=(123)$。因 $a,b$ 都自逆，$ba=(ab)^{-1}=(132)$。在群代数中，例 2.7 给出
$$
S_{kG}(ab)=ba=S_{kG}(b)S_{kG}(a)
\ne S_{kG}(a)S_{kG}(b)=ab.
$$
末尾的两个置换是不同的基向量，所以换底域也不会消除差别。

在函数一侧，记 $S=S_{k^G}$。由例 2.8，在任意 $(x,y)\in G\times G$ 处，
$$
(\Delta(Sf))(x,y)=f(y^{-1}x^{-1}),\qquad
\bigl((S\otimes S)\Delta f\bigr)(x,y)=f(x^{-1}y^{-1}).
$$
第一式是对乘积 $xy$ 整体取逆；第二式则是先对两个变量分别取逆，再照原次序相乘。取 $f=\delta_{ab}$，在 $(a,b)$ 处，第一式是 $f(ba)=0$，第二式是 $f(ab)=1$。把第二式在 $(y,x)$ 处取值才会与第一式一致。这次需要对调的是余乘法的两个变量，而不是函数值在 $k$ 中相乘的顺序。

## 2.5 乘积取反极时，为什么总要倒序

非交换群的倒序不是群元素特有的巧合。对一般 Hopf 代数，证明的办法还是找两张映射，验证它们是同一个对象的卷积逆。

**命题 2.10（反极反转乘法）。** 设 $H$ 是域 $k$ 上的 Hopf 代数，反极为 $S$。对任意 $a,b\in H$，有 $S(ab)=S(b)S(a)$，且 $S(1_H)=1_H$。

**证明。** 给 $H\otimes H$ 取张量积余代数。若 $\Delta(a)=\sum_i a'_i\otimes a''_i$，$\Delta(b)=\sum_j b'_j\otimes b''_j$，则规定
$$
\Delta_{H\otimes H}(a\otimes b)=
\sum_{i,j}(a'_i\otimes b'_j)\otimes(a''_i\otimes b''_j),
\qquad
\varepsilon_{H\otimes H}(a\otimes b)=\varepsilon(a)\varepsilon(b).
$$
这里先分别施加两次余乘，再排列张量位置；余结合律和余单位恒等式分别在 $a$、$b$ 的张量位置成立。因此命题 2.2 可用于 $\operatorname{Hom}_k(H\otimes H,H)$。其中 $u(a\otimes b)=\varepsilon(a)\varepsilon(b)1_H$。令 $m=m_H$，并定义 $L=S\circ m$ 和线性映射 $R(a\otimes b)=S(b)S(a)$。

因 $\Delta$ 保持乘法，$ab$ 的余乘为 $\sum_{i,j}a'_i b'_j\otimes a''_i b''_j$。故
$$
(L*m)(a\otimes b)
=\sum_{i,j}S(a'_i b'_j)a''_i b''_j
=\varepsilon(ab)1_H=u(a\otimes b).
$$
另一方面，
$$
\begin{aligned}
(m*R)(a\otimes b)
 &=\sum_{i,j}a'_i b'_j S(b''_j)S(a''_i)\\
 &=\varepsilon(b)\sum_i a'_iS(a''_i)
 =\varepsilon(a)\varepsilon(b)1_H.
\end{aligned}
$$
第二式先对 $b$ 的位置使用右反极等式，再对 $a$ 的位置使用同一个等式。由于纯张量张成输入空间，有 $L*m=u=m*R$，所以 $L=L*(m*R)=(L*m)*R=R$。最后，$\Delta(1_H)=1_H\otimes1_H$ 且 $\varepsilon(1_H)=1$，在 $1_H$ 处应用反极等式即得 $S(1_H)=1_H$。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1（两项拆分与卷积逆）。** 设 $k$ 是域，$C$ 有基 $c_0,c_1$。规定
$$
\begin{aligned}
\Delta_C(c_0)&=c_0\otimes c_0,& \varepsilon_C(c_0)&=1,\\
\Delta_C(c_1)&=c_0\otimes c_1+c_1\otimes c_0,& \varepsilon_C(c_1)&=0.
\end{aligned}
$$
验证这给出余结合、有余单位的余代数。设 $A$ 是任意结合、有单位的 $k$-代数，用 $(f(c_0),f(c_1))$ 表示线性映射 $f:C\to A$。写出卷积的坐标公式，并判定 $(a,b)$ 何时有双侧卷积逆，求出逆的坐标。不假设 $A$ 交换。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2（什么时候不用换序）。** 设 $G$ 是有限群，$k$ 是任意域。证明下列三个条件等价：

1. $G$ 是交换群。
2. 例 2.7 的 $S_{kG}$ 保持乘法。
3. 例 2.8 的 $S_{k^G}$ 满足 $\Delta\circ S_{k^G}=(S_{k^G}\otimes S_{k^G})\circ\Delta$，不必交换两个张量位置。

当这些条件成立时，两张反极是否一定都是恒等映射？说明理由。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3（有限幺半群的单侧检验）。** 设 $M$ 是有限幺半群，即带结合乘法和双侧单位元 $e$ 的有限集。对任意域 $k$，令 $kM$ 以 $M$ 为基，乘法由 $M$ 的乘法线性延拓。规定 $\Delta(x)=x\otimes x$、$\varepsilon(x)=1$，其中 $x\in M$。验证 $kM$ 是双代数，并证明以下三条等价：$M$ 是群；$kM$ 有反极；$\operatorname{id}_{kM}$ 有左卷积逆。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4（多项式与截断）。** 设 $k$ 是域。在 $H=k[t]$ 上以保单位代数同态定义 $\Delta_H(t)=t\otimes1+1\otimes t$、$\varepsilon_H(t)=0$。验证 $H$ 是双代数，并求其反极。再令 $B=k[t]/(t^2)$，记 $p$ 为 $t$ 的像。对哪些 $k$，可以用 $\Delta_B(p)=p\otimes1+1\otimes p$、$\varepsilon_B(p)=0$ 定义保单位代数同态，使 $B$ 成为双代数？在可以定义时，求 $B$ 的反极。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5（双代数同态保持反极）。** 设 $H,K$ 是同一域 $k$ 上的 Hopf 代数，反极分别为 $S_H,S_K$。设线性映射 $F:H\to K$ 保持乘法、单位、余乘法和余单位。证明 $F\circ S_H=S_K\circ F$。在证明中说明卷积在哪一个线性映射空间里进行。

</div>
