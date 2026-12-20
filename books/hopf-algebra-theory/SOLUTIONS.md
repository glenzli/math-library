# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 由命题 1.2，$\Delta_A[t^2]=[t^2]\otimes[t^2]$，而 $(t^2)^{-1}=t$，故 $S_A[t^2]=[t]$。由命题 1.3，$S_B\delta_t=\delta_{t^2}$。对于乘积为 $t$ 的有序对，第一项依次取 $e,t,t^2$，第二项就分别是 $t,e,t^2$。因此
$$
\Delta_B\delta_t
=\delta_e\otimes\delta_t+\delta_t\otimes\delta_e+\delta_{t^2}\otimes\delta_{t^2}.
$$
乘积为 $e$ 的有序对则给出
$$
\Delta_B\delta_e
=\delta_e\otimes\delta_e+\delta_t\otimes\delta_{t^2}
+\delta_{t^2}\otimes\delta_t.
$$
在第一因子上施加反极再逐点相乘，分别得到
$$
\begin{aligned}
m_B(S_B\otimes\mathrm{id})\Delta_B\delta_t
&=\delta_e\delta_t+\delta_{t^2}\delta_e+\delta_t\delta_{t^2}=0,\\
m_B(S_B\otimes\mathrm{id})\Delta_B\delta_e
&=\delta_e^2+\delta_{t^2}^2+\delta_t^2=\mathbf1.
\end{aligned}
$$
第一式中每个乘积的两因子指示不同的点；第二式则把三个指示函数各保留了一次。这两个结果分别等于 $\eta_B\varepsilon_B(\delta_t)$ 和 $\eta_B\varepsilon_B(\delta_e)$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 在任一基向量 $\delta_g$ 上，两种迭代余乘都给出 $\delta_g\otimes\delta_g\otimes\delta_g$。而
$$
(\widetilde\varepsilon\otimes\mathrm{id})\widetilde\Delta(\delta_g)
=\delta_g
=(\mathrm{id}\otimes\widetilde\varepsilon)\widetilde\Delta(\delta_g).
$$
由于这些等式是线性映射之间的等式，它们在整个 $B$ 上成立。

若 $g\ne h$，则 $\widetilde\Delta(\mathbf1)=\sum_a\delta_a\otimes\delta_a$ 在 $(g,h)$ 处取 $0$，而 $\mathbf1\otimes\mathbf1$ 在该处取 $1$。所以 $\widetilde\Delta$ 不保持单位。另一方面，按命题 1.3 的逐点乘法，$\delta_g\delta_h=0$，故
$$
\widetilde\varepsilon(\delta_g\delta_h)=0
\ne 1=\widetilde\varepsilon(\delta_g)\widetilde\varepsilon(\delta_h).
$$
所以 $\widetilde\varepsilon$ 不保持乘法。这两种失败在任意域上都成立。若 $G=\{e\}$，唯一的基向量是 $\delta_e$，而命题 1.3 给出 $\Delta_B\delta_e=\delta_e\otimes\delta_e$、$\varepsilon_B(\delta_e)=1$，正是题设的两条公式。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 由命题 1.2，若 $G$ 交换，则任意两个基向量满足 $[a][b]=[ab]=[ba]=[b][a]$，由双线性可知 $A$ 交换。反过来，若 $A$ 交换，则对每一对 $a,b$ 都有 $[ab]=[ba]$。不同群元素对应不同基向量，故 $ab=ba$。

在函数张量的坐标中，$\tau F$ 在 $(a,b)$ 处取 $F(b,a)$：对纯张量 $f\otimes h$，两边都是 $h(a)f(b)$，所以由线性知对任意 $F$ 都成立。再由命题 1.3，
$$
(\Delta_B f)(a,b)=f(ab),\qquad
(\tau\Delta_B f)(a,b)=f(ba).
$$
若 $G$ 交换，两式对所有 $a,b,f$ 都相等。若有 $ab\ne ba$，取 $f=\delta_{ab}$，两式分别为 $1$ 和 $0$，所以 $\tau\Delta_B\ne\Delta_B$。

在 $S_3$ 中，按题设的复合顺序，$pq=(123)$，而 $qp=(132)$。代入 $f=\delta_{pq}$，所求两个值分别是 $\delta_{pq}(pq)=1$ 和 $\delta_{pq}(qp)=0$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 在 $A=kG$ 中写 $u=\sum_g c_g[g]$。由命题 1.2，$\Delta_A u$ 在非对角基张量 $[a]\otimes[b]$（$a\ne b$）前的系数是 $0$，而 $u\otimes u$ 在该处的系数是 $c_ac_b$。故两个不同位置的系数不能同时非零。又因 $\varepsilon_A(u)=\sum_g c_g=1$，必有恰好一个系数非零，且它等于 $1$。反过来，命题 1.2 的公式说明每个 $[g]$ 都满足两项要求。因此答案恰为所有基向量 $[g]$。

在 $B=k^G$ 中，由命题 1.3，两项要求化为
$$
u(ab)=u(a)u(b)\quad(a,b\in G),\qquad u(e)=1.
$$
代入 $b=a^{-1}$ 得 $u(a)u(a^{-1})=1$，故所有值都在乘法群 $k^\times=k\setminus\{0\}$ 中。这些条件恰好说明 $u:G\to k^\times$ 是群同态；反过来，每个这样的同态都满足上面两式，因而满足题设的两项要求。

若 $G=C_2=\{e,s\}$，则 $u(e)=1$，只需确定 $r=u(s)$。含 $e$ 的乘积不再增加限制，而 $ss=e$ 要求 $r^2=1$。在域中，$(r-1)(r+1)=0$ 当且仅当 $r=1$ 或 $r=-1$。特征不为 $2$ 时，这给出两个不同的函数；特征为 $2$ 时，两值重合，只得到常值 $1$ 的函数。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 记两个群的单位元为 $e_G,e_K$。群同态满足 $\phi(e_G)=e_K$，且 $\phi(a^{-1})=\phi(a)^{-1}$，因为 $\phi(a)\phi(a^{-1})=\phi(aa^{-1})=e_K$。

先看 $L$。于群代数一侧用下标注明群，由命题 1.2，对 $a,b\in G$ 有
$$
\begin{aligned}
L([a][b])&=[\phi(ab)]=[\phi(a)\phi(b)]=L([a])L([b]),\\
L([e_G])&=[e_K],\\
\Delta_{kK}L([a])&=[\phi(a)]\otimes[\phi(a)]
=(L\otimes L)\Delta_{kG}[a],\\
\varepsilon_{kK}L([a])&=1=\varepsilon_{kG}([a]),\\
S_{kK}L([a])&=[\phi(a)^{-1}]=[\phi(a^{-1})]=L(S_{kG}[a]).
\end{aligned}
$$
由线性以及乘法的双线性，$L$ 保持全部结构。

再看 $P$。对 $f,h\in k^K$，$(P(fh))(a)=f(\phi(a))h(\phi(a))=(P(f)P(h))(a)$，且 $P$ 把常值 $1$ 送到常值 $1$。在命题 1.3 所用的张量坐标中，$((P\otimes P)F)(a,b)=F(\phi(a),\phi(b))$；这一式在纯张量上由 $P$ 的定义得到，再线性延拓。因此
$$
(\Delta_{k^G}P(f))(a,b)=f(\phi(ab))
=f(\phi(a)\phi(b))
=\bigl((P\otimes P)\Delta_{k^K}f\bigr)(a,b).
$$
余单位满足 $\varepsilon_{k^G}(P(f))=f(\phi(e_G))=f(e_K)=\varepsilon_{k^K}(f)$。反极满足
$$
(S_{k^G}P(f))(a)=f(\phi(a^{-1}))
=f(\phi(a)^{-1})=(P(S_{k^K}f))(a).
$$
故 $P$ 也保持全部结构。

最后，命题 1.4 的配对给出
$$
\langle L([a]),f\rangle_K=f(\phi(a))
=\langle [a],P(f)\rangle_G.
$$
该式对 $[a]$ 线性延拓后，正是 $P$ 为 $L$ 的转置所需的等式。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1。** 在 $c_0$ 上，两种迭代余乘法都给出 $c_0\otimes c_0\otimes c_0$。在 $c_1$ 上，先拆左分量和先拆右分量都给出
$$
c_0\otimes c_0\otimes c_1+
c_0\otimes c_1\otimes c_0+
c_1\otimes c_0\otimes c_0.
$$
故余结合律在一组基上成立。对 $c_0$，左边或右边施加 $\varepsilon_C$ 都给回 $c_0$；对 $c_1$，无论在哪一边施加 $\varepsilon_C$，都恰好保留该边为 $c_0$ 的那一项，结果是 $c_1$。由线性，两条余单位恒等式成立。

由定义 2.1，对应于 $(a,b)$ 和 $(c,d)$ 的两张映射，其卷积在 $c_0$ 处取 $ac$，在 $c_1$ 处取 $ad+bc$，故
$$
(a,b)*(c,d)=(ac,ad+bc).
$$
命题 2.2 的卷积单位在这里为 $(1_A,0)$。如果 $(a,b)$ 有双侧逆 $(c,d)$，比较两种次序乘积的第一坐标，得 $ac=ca=1_A$，所以 $a$ 可逆且 $c=a^{-1}$。再由 $ad+ba^{-1}=0$ 得 $d=-a^{-1}ba^{-1}$。

反之，若 $a$ 可逆，取 $(c,d)=(a^{-1},-a^{-1}ba^{-1})$。两种乘积的第一坐标都是 $1_A$；第二坐标分别为
$$
a(-a^{-1}ba^{-1})+ba^{-1}=0,\qquad
a^{-1}b+(-a^{-1}ba^{-1})a=0.
$$
所以 $(a,b)$ 有双侧卷积逆当且仅当 $a$ 可逆，逆就是 $(a^{-1},-a^{-1}ba^{-1})$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2。** 对任意 $x,y\in G$，例 2.7 给出 $S_{kG}(xy)=y^{-1}x^{-1}$，而 $S_{kG}(x)S_{kG}(y)=x^{-1}y^{-1}$。因这两个值都是群基中的向量，它们相等当且仅当对应的群元素相等。对等式两边取群逆，便得到 $xy=yx$。反过来，若 $G$ 交换，保持乘法的等式在任意一对基向量上成立；等式两侧对两个输入分别线性，所以它对所有输入成立。这证明了条件 1 与条件 2 等价。

按例 2.8，条件 3 要求对任意 $x,y\in G$ 和 $f\in k^G$ 有
$$
f(y^{-1}x^{-1})=f(x^{-1}y^{-1}).
$$
若两个输入不同，取 $f=\delta_{y^{-1}x^{-1}}$，就会得到左边为 $1$、右边为 $0$。因此条件 3 等价于对所有 $x,y$ 有 $y^{-1}x^{-1}=x^{-1}y^{-1}$，也就是条件 1。

交换性并不要求每个元素都自逆。两张反极各自等于恒等映射的充要条件都是对所有 $g\in G$ 有 $g=g^{-1}$：在群代数中比较群基，在函数代数中比较 $\delta_g$ 基即可。例如三阶循环群是交换群，但非单位生成元与它的逆不同，两张反极都不是恒等映射。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3。** $M$ 的结合律和单位性质经线性延拓给出 $kM$ 的结合律和单位 $e$。对每个基向量 $x$，两种迭代余乘法都得到 $x\otimes x\otimes x$，在任一侧施加 $\varepsilon$ 都得到 $x$。因此余结合律和余单位恒等式成立。对基向量 $x,y$，
$$
\Delta(xy)=xy\otimes xy=\Delta(x)\Delta(y),\qquad
\varepsilon(xy)=1=\varepsilon(x)\varepsilon(y).
$$
由双线性，这些等式对 $kM$ 的任意两个元素成立。又 $\Delta(e)=e\otimes e$、$\varepsilon(e)=1$，所以按定义 2.4 中的双代数条件，$kM$ 是双代数。

若 $M$ 是群，例 2.7 的条件满足，因而 $kM$ 有反极。若 $kM$ 有反极，定义 2.4 说明它就是恒等映射的左卷积逆。

最后，设 $T*\operatorname{id}_{kM}=u_{kM,kM}$。对每个 $x\in M$，由定义 2.1 和命题 2.2，等式在 $x$ 处给出 $T(x)x=e$。写 $T(x)=\sum_{y\in M}a_y y$，则 $\sum_{y\in M}a_y(yx)=e$。如果没有 $y$ 满足 $yx=e$，左边的基向量 $e$ 的系数就是 $0$，与右边的系数 $1$ 矛盾。所以 $M$ 的每个元素都有左逆元。对固定的 $x$，取 $yx=e$，再给 $y$ 取一个左逆元 $z$，满足 $zy=e$。于是
$$
z=z(yx)=(zy)x=x,
$$
从而 $xy=zy=e$。故每个 $x$ 都有双侧逆元，$M$ 是群。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4。** 多项式代入给出题设的两个保单位代数同态。两种迭代余乘法都是从 $k[t]$ 到 $H^{\otimes 3}$ 的保单位代数同态，且都把 $t$ 送到
$$
t\otimes1\otimes1+1\otimes t\otimes1+1\otimes1\otimes t.
$$
同样，$(\varepsilon_H\otimes\operatorname{id}_H)\circ\Delta_H$ 和 $(\operatorname{id}_H\otimes\varepsilon_H)\circ\Delta_H$ 都保单位，并把 $t$ 送到 $t$。保单位代数同态在生成元 $t$ 上的取值决定它在所有多项式上的取值，故余结合律和两条余单位恒等式成立。

取 $S_H(f(t))=f(-t)$。这是保单位的代数同态。因为 $H$ 交换，$m_H:H\otimes H\to H$ 也是保单位代数同态：在纯张量上，$m_H((a\otimes b)(c\otimes d))=acbd=(ab)(cd)$，再用双线性即可。故 $S_H*\operatorname{id}_H$ 和 $\operatorname{id}_H*S_H$ 都是保单位代数同态，分别把 $t$ 送到 $-t+t$ 和 $t-t$。这两个值都是 $0$，等于 $(\eta_H\circ\varepsilon_H)(t)$。三张映射都保单位且在 $t$ 上相等，所以在整个 $H$ 上相等。由定义 2.4，这就是反极。

在 $B$ 中，$1,p$ 是一组基，$p^2=0$。若题设的 $\Delta_B$ 是代数同态，就必须有
$$
0=\Delta_B(p^2)=(p\otimes1+1\otimes p)^2=2p\otimes p.
$$
由于 $p\otimes p$ 是张量积的一枚基向量，必要条件是 $\operatorname{char}k=2$。反之，在特征 $2$ 时，这个平方确为 $0$，而 $\varepsilon_B(p)=0$ 也尊重平方为零的关系，所以两个保单位代数同态都定义良好。两种迭代余乘法在 $1$ 上同取 $1\otimes1\otimes1$，在 $p$ 上同取
$$
p\otimes1\otimes1+1\otimes p\otimes1+1\otimes1\otimes p.
$$
两条余单位复合都固定 $1,p$。所以此时 $B$ 是双代数。

特征 $2$ 时，$\operatorname{id}_B*\operatorname{id}_B$ 在 $1$ 上取 $1$，在 $p$ 上取 $p+p=0$，与 $\eta_B\circ\varepsilon_B$ 在基上的取值相同。按定义 2.4，$B$ 的反极就是 $\operatorname{id}_B$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5。** 取卷积空间 $\operatorname{Hom}_k(H,K)$。输入端用 $H$ 的余代数结构，输出端用 $K$ 的代数结构，满足命题 2.2 的条件，单位为 $u_{H,K}=\eta_K\circ\varepsilon_H$。记 $L=F\circ S_H$、$R=S_K\circ F$。

因为 $F$ 保乘法，有 $m_K\circ(F\otimes F)=F\circ m_H$。再用 $H$ 的左反极等式和 $F\circ\eta_H=\eta_K$，得到
$$
\begin{aligned}
L*F
&=m_K\circ(F\otimes F)\circ(S_H\otimes\operatorname{id}_H)\circ\Delta_H\\
&=F\circ m_H\circ(S_H\otimes\operatorname{id}_H)\circ\Delta_H\\
&=F\circ\eta_H\circ\varepsilon_H=u_{H,K}.
\end{aligned}
$$
另一方面，$(F\otimes F)\circ\Delta_H=\Delta_K\circ F$。用 $K$ 的右反极等式和 $\varepsilon_K\circ F=\varepsilon_H$，得到
$$
\begin{aligned}
F*R
&=m_K\circ(\operatorname{id}_K\otimes S_K)\circ(F\otimes F)\circ\Delta_H\\
&=m_K\circ(\operatorname{id}_K\otimes S_K)\circ\Delta_K\circ F\\
&=\eta_K\circ\varepsilon_K\circ F=u_{H,K}.
\end{aligned}
$$
由命题 2.2 的结合律和单位性质，
$$
L=L*(F*R)=(L*F)*R=R.
$$
因此 $F\circ S_H=S_K\circ F$。

</div>
