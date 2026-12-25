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

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 的解答。** 由例题 3.6，群状元就是乘法值的群同态。本原元就是加法值的群同态。乘法值同态取 $\lambda=f(a)$，关系 $a^n=1$ 恰要求 $\lambda^n=1$；对每个满足条件的 $\lambda\in k^\times$，公式 $f(a^j)=\lambda^j$ 定义所求函数，因为把 $j$ 改变 $n$ 的倍数不改函数值。把所有这些 $\lambda$ 各取一次，就是全体群状元，根必须属于底域。

加法值同态取 $b=f(a)$，得到 $f(a^j)=j b$，相容的充要条件是 $n b=0$。在特征零时，这只允许 $b=0$；在特征为素数 $p$ 时，若 $p\nmid n$，$n$ 在 $k$ 中非零，也只允许 $b=0$。若 $p\mid n$，则任意 $b\in k$ 都允许，取值 $f\mapsto f(a)$ 是到 $k$ 的线性同构，故本原空间一维。其余两种情形本原空间是零维。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 的解答。** 由命题 3.2，$g^{-1}$ 群状。保乘法性给出
$$
\Delta(g^{-1}x)=(g^{-1}\otimes g^{-1})(x\otimes g+g\otimes x)
=g^{-1}x\otimes1+1\otimes g^{-1}x.
$$
若反过来 $y$ 本原，则 $\Delta(gy)=(g\otimes g)(y\otimes1+1\otimes y)=gy\otimes g+g\otimes gy$。所以两种构造互为逆。由本原元余单位为零与 $\varepsilon(g)=1$，$\varepsilon(x)=\varepsilon(g)\varepsilon(g^{-1}x)=0$。左反极等式在 $x$ 处成为 $S(x)g+S(g)x=0$，代入 $S(g)=g^{-1}$ 后在右侧乘 $g^{-1}$，得到
$$
S(x)=-g^{-1}xg^{-1}.
$$
这个式子的次序也和 $S(gy)=S(y)S(g)=-yg^{-1}$ 一致。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 的解答。** 令 $(X_1,X_2)$ 和 $(Y_1,Y_2)$ 分别表示余乘的两组变量。$f$ 本原当且仅当
$$
f(X_1+Y_1,X_2+Y_2)=f(X_1,X_2)+f(Y_1,Y_2).
$$
代入 $X_2=Y_1=0$ 得 $f(x,y)=f(x,0)+f(0,y)$，因此没有混合项。令 $X_2=Y_2=0$、再令 $X_1=Y_1=0$，分别得到两个单变量多项式都满足加法的本原条件。反过来，两个这样的单变量多项式相加，显然满足两变量等式。应用定理 3.7，特征零时基为 $x,y$；特征 $p>0$ 时基为 $\{x^{p^r},y^{p^r}: r\ge0\}$。这些单项式的线性独立性来自多项式环的单项式基。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 的解答。** 使用张量积代数的乘法逐项展开 $\Delta(x)^2,\Delta(x)\Delta(y),\Delta(y)\Delta(x),\Delta(y)^2$。减去两端的 $z\otimes1+1\otimes z$，其中 $z=a x^2+bxy+cyx+d y^2$，余下
$$
2a\,x\otimes x+(b+c)(x\otimes y+y\otimes x)+2d\,y\otimes y.
$$
四个纯张量线性无关，所以 $z$ 本原恰在 $2a=0$、$b+c=0$、$2d=0$ 时成立。若特征不等于二，这要求 $a=d=0,c=-b$，本原空间由 $xy-yx$ 张成。若特征等于二，$a,d$ 任意，$c=-b$ 仍是唯一约束；因此一组基为 $x^2,xy-yx,y^2$，在特征二中 $xy-yx=xy+yx$。这些向量的独立性来自自由结合代数的字基。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 的解答。** 若 $x=\sum_t a_t t$，对 $t\notin\{g,h\}$，左侧不含 $t\otimes g$ 项，因为 $\Delta$ 在群基上只有对角项；右侧此项系数为 $a_t$，故 $a_t=0$。若 $g=h$，这只留下 $x=a_g g$，在 $g\otimes g$ 处得到 $a_g=2a_g$，所以 $x=0$。

若 $g\ne h$，写 $x=a_g g+a_h h$。左侧为 $a_g g\otimes g+a_h h\otimes h$，右侧除这两项外还有 $(a_g+a_h)h\otimes g$。故所求条件恰是 $a_h=-a_g$，也就得到全部解 $x=a_g(g-h)$。该计算在任意特征下成立。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 的解答。** 在 $\Delta(a)\Delta(b)\Delta(c)$ 中，每个位置独立选择落到哪一边，且两边的乘积都保留原有先后。去掉左空和右空两项，得到
$$
\widetilde\Delta(abc)
=a\otimes bc+b\otimes ac+c\otimes ab+ab\otimes c+ac\otimes b+bc\otimes a.
$$
对一次积，左递推给 $S(a)=-a$ 等，对任意两个本原元 $v,w$，同一递推给
$$
S(vw)=-vw-S(v)w-S(w)v=wv .
$$
于是
$$
\begin{aligned}
S(abc)&=-abc-\bigl(S(a)bc+S(b)ac+S(c)ab+S(ab)c+S(ac)b+S(bc)a\bigr)\\
&=-abc-\bigl(-abc-bac-cab+bac+cab+cba\bigr)=-cba .
\end{aligned}
$$
这里每项只调用较低次数的反极，结果不靠预先知道反乘法式。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 的解答。** 代入 $t\otimes t$ 与 $1$ 定义两个保幺代数同态。两次余乘在 $t$ 上都给 $t\otimes t\otimes t$，取左或右余单位都给 $t$，所以作为代数同态这些等式在整个多项式代数上成立。双代数里 $t$ 群状；若有反极，必须满足 $S(t)t=1$。但 $t$ 不是 $k[t]$ 的乘法单位，因为 $t$ 乘任一多项式的常数项为零。因此没有反极。按通常次数，$\Delta(t)$ 的两侧次数是 $(1,1)$，总数为二，不是一；且 $\varepsilon(t)$ 并非零，故这里不适用定理 4.3。

在 Laurent 多项式环中 $t$ 可逆，$t\otimes t$ 也可逆；所以代入延拓到 $t^{-1}$，得到 $\Delta(t^j)=t^j\otimes t^j$、$\varepsilon(t^j)=1$，对所有 $j\in\mathbb Z$ 有效。用这些基项即可检验余结合与余单位。令 $S(t^j)=t^{-j}$ 并线性延拓，对每个基项，左右反极式都变成 $t^{-j}t^j=t^jt^{-j}=1$。所以反极把 $f(t)$ 送到 $f(t^{-1})$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 的解答。** 记 $\bar t$ 为剩余类。要将余乘传过商，必须让生成关系 $t^d=0$ 在目标张量积代数里仍然为零，也就是
$$
(\bar t\otimes1+1\otimes\bar t)^d
=\sum_{i=1}^{d-1}\binom d i\,\bar t^{\,i}\otimes\bar t^{\,d-i}=0.
$$
首尾两项已经因 $\bar t^d=0$ 消失；其他张量项都是张量积基里面的不同元素，尚未因商关系消失。因此恰要所有中间二项式系数在 $k$ 中为零。特征零时 $d\ne0$，故不可能。特征 $p>0$ 时按定理 3.7 的同一二项式论证，写 $d=p^r m$、$p\nmid m$；若 $m>1$，混合项 $X^{(m-1)p^r}Y^{p^r}$ 的系数 $m$ 非零；若 $m=1$，只出现首尾。所以恰当且仅当 $d=p^r$。

此时取商余乘同态已定义；余单位因 $\varepsilon(t)=0$ 直接传过商，原来的余结合与余单位等式经商映射下传。原反极 $f(t)\mapsto f(-t)$ 也保持理想 $(t^d)$，因此落到商里并继续满足两条反极式。故可行情形下 $S(\bar t^{\,j})=(-1)^j\bar t^{\,j}$，对基中 $0\le j<d$ 有效。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 的解答。** 将单独的 $a$ 插在 $ab$ 的前面或中间，都得到 $aab$；插在末尾得到 $aba$。所以 $(ab)^\vee a^\vee=2(aab)^\vee+(aba)^\vee$。洗牌两个有标签的 $ab$ 时，选择给第一份的两个位置，有 $\binom42=6$ 种。在第 $1,2$ 位或第 $3,4$ 位给第一份，得到 $abab$，共两种；其余四种得到 $aabb$。因此
$$
(ab)^\vee(ab)^\vee=2(abab)^\vee+4(aabb)^\vee.
$$
按四个切口，
$$
\Delta^\vee((aab)^\vee)=
\varnothing^\vee\otimes(aab)^\vee+
a^\vee\otimes(ab)^\vee+
(aa)^\vee\otimes b^\vee+
(aab)^\vee\otimes\varnothing^\vee .
$$
由命题 4.4 的反极和定理 4.5 的对偶公式，$S^\vee((aab)^\vee)=-(baa)^\vee$。若特征为二，两个乘积分别变成 $(aba)^\vee$ 和零；这正是洗牌通过底域计数后允许的抵消。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 的解答。** 在原多项式 Hopf 代数里，
$$
\Delta(t^n)=\sum_{r+s=n}\binom n r\,t^r\otimes t^s,\qquad
t^r t^s=t^{r+s},\qquad S(t^n)=(-1)^n t^n.
$$
因此对偶乘积 $e_i e_j$ 只在 $t^{i+j}$ 上可能非零，其取值为 $\binom{i+j}{i}$；对偶余乘 $\Delta^\vee e_n$ 在 $t^r\otimes t^s$ 上恰在 $r+s=n$ 时取 $1$；对偶反极直接取原反极后的值。故
$$
e_i e_j=\binom{i+j}{i}e_{i+j},\qquad
\Delta^\vee e_n=\sum_{r+s=n}e_r\otimes e_s,\qquad
S^\vee e_n=(-1)^n e_n,
$$
单位为 $e_0$，余单位为在 $1$ 处取值。

对每个 $n\ge0$，由乘法归纳得到 $e_1^n=n!\,e_n$。在特征零时所有 $n!$ 可逆，所以把一个多项式变量送到 $e_1$ 给出代数同构；$e_1$ 本原、余单位为零、反极为负，同构也保持 Hopf 结构。在特征 $p>0$ 时，$e_1$ 非零而 $e_1^p=p!\,e_p=0$。普通多项式域系数环没有非零幂零元，因为多项式乘积的最高次系数是两个非零最高次系数的乘积。因此此时连代数也不同构。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 对 $v_1$，两条余模公理由 $g$ 群状直接满足。对 $v_2$，比较 $v_1$ 的系数，余结合律要求 $\Delta u=g\otimes u+u\otimes h$，余单位式要求 $\varepsilon(u)=0$；比较 $v_2$ 的系数则得到已知的 $h$ 群状条件。这些同样足够，因两公理只需在 $v_1,v_2$ 上检查。

在 $k[G]$ 中，$g,h$ 是群元素基中的两个不同元素。写 $u=\sum_{z\in G}a_z z$。若 $z\ne g,h$，$z\otimes z$ 在 $\Delta u$ 中的系数是 $a_z$，在右侧的系数为零，故 $a_z=0$。再比较 $g\otimes h$ 的系数，得 $a_g+a_h=0$。因而 $u=a_g(g-h)$；直接取余乘及余单位可见每个这样的 $u$ 都符合条件。取 $w_1=v_1,\ w_2=v_2-a_gv_1$，则
$$
\rho(w_2)=v_1\otimes a_g(g-h)+v_2\otimes h-a_gv_1\otimes g
=w_2\otimes h .
$$
所以在新基上，两向量分别只有一个群标签。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 先核对余结合：对 $c_{ij}$，
$$
(\Delta\otimes\operatorname{id})\Delta(c_{ij})
=\sum_{\ell,a}c_{ia}\otimes c_{a\ell}\otimes c_{\ell j}.
$$
另一侧为 $\sum_{\ell,a}c_{i\ell}\otimes c_{\ell a}\otimes c_{aj}$，交换求和字母后相同。对任一张量槽用 $\varepsilon(c_{ij})=\delta_{ij}$，求和只剩原来的 $c_{ij}$。因此这是余代数。

令 $\varphi_{ij}$ 为 $c_{ij}$ 的对偶基。计算
$$
(\varphi_{ij}*\varphi_{k\ell})(c_{ab})
=\sum_m\varphi_{ij}(c_{am})\varphi_{k\ell}(c_{mb})
=\delta_{jk}\delta_{ia}\delta_{\ell b}.
$$
故 $\varphi_{ij}*\varphi_{k\ell}=\delta_{jk}\varphi_{i\ell}$，单位为 $\sum_i\varphi_{ii}$，即对偶代数是矩阵单位给出的 $M_d(k)$。命题 5.3 的公式满足已核对的两条系数等式，给出了 $V$ 上的余作用。由定理 5.4，
$$
\varphi_{ij}\cdot v_a=\sum_b v_b\varphi_{ij}(c_{ba})=\delta_{ja}v_i,
$$
正是矩阵单位对列向量的标准左作用。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 按群乘法从右至左复合，$gh=(123)$，$hg=(132)$，二者不同；不论用哪种复合约定，它们仍不同。由命题 5.5，源向量 $v\otimes w$ 的标签为 $gh$，目标向量 $w\otimes v$ 的标签为 $hg$。记翻转为 $F$，则
$$
(F\otimes\operatorname{id})\rho(v\otimes w)
=(w\otimes v)\otimes gh,\qquad
\rho(F(v\otimes w))=(w\otimes v)\otimes hg.
$$
因 $w\otimes v$ 非零，且 $gh,hg$ 是群代数中不同的基元素，这两个输出不相等。故翻转不保余作用；失败来自标签相乘的非交换性，而不是向量空间的翻转本身有问题。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 在 $k^G$ 中，
$$
\Delta(\delta_a)=\sum_{bc=a}\delta_b\otimes\delta_c,\qquad
\varepsilon(\delta_a)=\delta_{a,e}.
$$
因此 $(\rho\otimes\operatorname{id})\rho(v)$ 在最后两槽的 $\delta_g\otimes\delta_h$ 系数为 $T_g(T_h(v))$，而 $(\operatorname{id}\otimes\Delta)\rho(v)$ 的相同系数为 $T_{gh}(v)$。比较得到 $T_gT_h=T_{gh}$；余单位则给 $T_e=\operatorname{id}_V$。由前式，$T_{g^{-1}}$ 是 $T_g$ 的两侧逆，所以这正是一个左群表示。

反过来，给定满足这些式子的表示，令 $\rho(v)=\sum_{g\in G}T_g(v)\otimes\delta_g$；群有限保证和式有限。上述系数计算可读成反方向：表示的两个条件分别保证余结合与余单位成立。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 展开 $\rho(v)=\sum_{n\ge0}D_n(v)\otimes x^n$，其中 $D_n:V\to V$ 为取 $x^n$ 系数得到的线性映射。因 $V$ 有有限基，每个基向量的余作用都只用有限多个 $x^n$，取各上界的最大值便得到对整个 $V$ 的统一上界。故当 $n$ 足够大时 $D_n=0$。余单位给 $D_0=\operatorname{id}$，由
$$
\Delta x^n=\sum_{i+j=n}\binom ni x^i\otimes x^j
$$
比较余结合式两边的 $x^i\otimes x^j$ 系数，得 $D_iD_j=\binom{i+j}{i}D_{i+j}$。令 $D=D_1$，则 $D D_j=(j+1)D_{j+1}$，递推给 $D^n=n!D_n$。因为 $D_n$ 最终为零，所以 $D$ 幂零。特征零允许解出 $D_n=D^n/n!$。

反过来，任取幂零 $D$，用这一公式定义 $D_n$，高次项全零，故得到有限和；$D_0=\operatorname{id}$ 且
$$
D_iD_j=\frac{D^{i+j}}{i!j!}=\binom{i+j}{i}\frac{D^{i+j}}{(i+j)!}.
$$
比较同一组系数便得到两条余模公理。两个构造彼此逆；保持余作用的映射必与 $x$ 的系数 $D$ 交换，而与 $D$ 交换也会与所有 $D^n/n!$ 交换，故正好是相应的结构映射。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 对任意群元素 $a,b$，
$$
(\Delta S(f))(a,b)=f((ab)^{-1})=f(b^{-1}a^{-1}).
$$
而 $((S\otimes S)\operatorname{flip}\Delta(f))(a,b)$ 先交换变量次序再在各分量取逆，给出 $\Delta(f)(b^{-1},a^{-1})=f(b^{-1}a^{-1})$。两者在每个 $(a,b)$ 相等，故余乘相等。

若去掉翻转，则相应值为 $f(a^{-1}b^{-1})$。取 $a=(12),b=(23)$，则 $a,b$ 不交换，所以 $b^{-1}a^{-1}\ne a^{-1}b^{-1}$。令 $f$ 为点函数 $\delta_{b^{-1}a^{-1}}$，正确的左侧取 $1$，去掉翻转后的值取 $0$，不能相等。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 按给定作用，先作用 $h$ 再作用 $k$ 得 $T_kT_h(w)\otimes ghk=T_{hk}(w)\otimes g(hk)$，作用单位时不变，故是右模。余作用的标签是当前的 $g$；由于 $g$ 群状，迭代后得到 $(w\otimes g)\otimes g\otimes g$，取余单位也给回原向量。

相容式左边是 $(T_h(w)\otimes gh)\otimes gh$，右边同样是 $(T_h(w)\otimes gh)\otimes gh$，因为 $h$ 的余乘为 $h\otimes h$。这些基情形线性延拓即得一般结论。比较标签分量，余不变部分为 $W\otimes ke$。于是
$$
\Phi((w\otimes e)\otimes g)=T_g(w)\otimes g,\qquad
\Psi(w\otimes g)=(T_{g^{-1}}(w)\otimes e)\otimes g.
$$
第一式来自右作用定义。第二式中 $P(w\otimes g)$ 是把 $S(g)=g^{-1}$ 作用回去，因此得到 $T_{g^{-1}}(w)\otimes e$。由于 $T_gT_{g^{-1}}$ 和 $T_{g^{-1}}T_g$ 均为恒等，两式直接互逆。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** $H$ 的正则右作用和余乘相容，是例题 6.3 中取 $V=k$ 的情形。由于 $x$ 本原，$S(x)=-x$，由反乘法性有 $S(x^j)=(-1)^jx^j$。因此
$$
P(x^n)=\sum_{j=0}^n\binom nj x^j S(x^{n-j})
=x^n\sum_{j=0}^n\binom nj(-1)^{n-j}.
$$
当 $n>0$ 时最后的标量和是 $(1-1)^n=0$；当 $n=0$ 时只有一项，值为 $1$。于是
$$
\Psi(x^n)=\sum_{j=0}^n\binom nj P(x^j)\otimes x^{n-j}
=1\otimes x^n.
$$
这些都是整数系数的二项式恒等式，没有除法，因此正特征中同样成立。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 由例题 6.3，两边的余不变元分别为 $U\otimes k1$ 和 $V\otimes k1$。凡保持余作用的映射都把余不变元送到余不变元。因此 Hopf 模映射 $F$ 在 $u\otimes1$ 上有唯一写法 $F(u\otimes1)=f(u)\otimes1$，其中 $f$ 为线性映射。由保持右作用，
$$
F(u\otimes h)=F((u\otimes1)\cdot h)
=(f(u)\otimes1)\cdot h=f(u)\otimes h.
$$
反向任取线性 $f$，因它只作用在第一槽，$f\otimes\operatorname{id}_H$ 逐式与例题 6.3 的右作用与余作用相容。

对一般 $M,N$，用定理 6.5 的同构把它们分别换成 $M^{\operatorname{co}H}\otimes H$ 和 $N^{\operatorname{co}H}\otimes H$。所得 Hopf 模映射恰由线性映射 $f:M^{\operatorname{co}H}\to N^{\operatorname{co}H}$ 决定，显式为 $\Phi_N(f\otimes\operatorname{id}_H)\Psi_M$。这个 $f$ 正是原映射在余不变子空间上的限制。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 每个 $t^{n+1}$ 都群状，因此两次余作用的比较给出同一个三重张量
$$
t^n\otimes t^{n+1}\otimes t^{n+1},
$$
而取余单位给 $t^n$。对基向量 $t^n$ 及作用元 $t^m$，相容式左边为 $t^{n+m}\otimes t^{n+m+1}$，右边为
$$
(t^n\cdot t^m)\otimes t^{n+1}t^m=t^{n+m}\otimes t^{n+m+1},
$$
故相容。若 $z=\sum_n a_n t^n$ 余不变，则 $\sum_n a_n t^n\otimes t^{n+1}=z\otimes1$。在左侧最后一个槽取常数项得到零，在右侧得到 $z$，所以 $z=0$。因此 $M^{\operatorname{co}B}=0$，而 $M=B$ 非零，不可能被 $M^{\operatorname{co}B}\otimes B$ 重建。

这里确实无法取反极：$t$ 是群状元，反极等式将要求 $S(t)t=1$，但 $t$ 在 $k[t]$ 中不可逆。失败与定理 6.5 不矛盾，它说明两种结构相容本身不能代替反极公理。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** $\varepsilon(t^m)=0$，$S(t^m)=(-t)^m$，所以余单位与反极总是满足条件。记 $X=t\otimes1$、$Y=1\otimes t$。两槽同时模去 $(t^m)$ 后，$\Delta(t^m)$ 在 $k[X,Y]/(X^m,Y^m)$ 中的像为
$$
\sum_{j=1}^{m-1}\binom mj X^jY^{m-j}.
$$
这里出现的单项式互异且都未被模去，故像为零当且仅当各中间系数都在 $k$ 中为零。特征零时，$m>1$ 的 $j=1$ 项系数为 $m\ne0$，所以只有 $m=1$ 可行。特征 $p$ 时，若 $m=p^a$，便有 $(X+Y)^m=X^m+Y^m$。若 $m=p^a u$、$p\nmid u$ 且 $u>1$，则 $(X+Y)^m=(X^{p^a}+Y^{p^a})^u$，其中 $X^{p^a}Y^{m-p^a}$ 的系数是 $u\ne0$，这一项两指数都严格小于 $m$，故不行。由命题 7.4 的生成元判据，恰是所列情形给出 Hopf 理想。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 共轭 $(123)(12)(123)^{-1}=(23)$ 不在 $L$，所以 $L$ 不是正规子群。但限制映射 $r:k^G\to k^L$ 仍是满射 Hopf 态射。它的核是所有在 $1_G,(12)$ 处为零的函数，基可取 $\delta_g$（$g\in G\setminus L$），故维数为 $6-2=4$。

对任意 $l\in L$ 和 $f\in k^G$，转置 $r^*$ 在群基元 $[l]$ 上经配对读出的值是 $r(f)(l)=f(l)$。因此 $r^*:kL\to kG$ 就是把每个 $[l]$ 送到同名群基元的包含。这里转置方向是由函数商变成群代数的嵌入，而不是群代数的商。使嵌入保乘法、余乘和逆，只要求 $L$ 是子群，不需要它在 $G$ 中正规。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** 将生成元右乘 $[g^{-2}]$，得到 $[1_G]-[g^3]$；反过来再右乘 $[g^2]$，得到原生成元。这两个生成元给出同一个理想。由命题 7.4 它是 Hopf 理想，并且由群元素在商中与单位元相等这一关系，其对应的子群是 $N=\langle g^3\rangle$。确实，$N=\{1_G,g^3\}$，由 $[g^3]-[1_G]$ 已生成 $N$ 所有单位差构成的理想。定理 7.5 给出商 $k(G/N)\cong kC_3$，可取 $[1_G],[g],[g^2]$ 的像作基。

特征 $3$ 中仍有这三个不同的群基元，其中的线性独立性不受特征影响；所以正规子群、商的群代数描述与商基都不变。代数内部却会表现出不同性质，例如记 $u$ 为 $[g]$ 的像，特征 $3$ 时 $(u-1)^3=u^3-1=0$。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 写 $\pi:H\to H/I$。转置 $\pi^*:\psi\mapsto\psi\pi$ 是单射，像恰是杀掉 $I$ 的函数：这样的线性函数唯一经商向量空间分解。对 $\psi,\theta\in (H/I)^*$，由 $\pi$ 保余乘，
$$
\bigl((\psi\pi)(\theta\pi)\bigr)(h)
=(\psi\otimes\theta)((\pi\otimes\pi)\Delta_H(h))
=(\psi\theta)(\pi(h)).
$$
所以转置保乘法。由 $\pi(ab)=\pi(a)\pi(b)$，对 $a\otimes b$ 取值可同样核查它保余乘。有限维性保证配对张量与完整的张量对偶空间一致，故逐项取值确定了余乘映射。单位、余单位和反极的检查分别是 $\pi$ 保余单位、单位和反极的转置。因此 $\pi^*$ 是 Hopf 嵌入，像是 Hopf 子代数 $I^\perp$。

反过来，$B\hookrightarrow H^*$ 是 Hopf 嵌入；转置得到满射 $(H^*)^*\to B^*$，满射性可用任意线性函数从子空间延拓到全空间。按自然配对 $(H^*)^*\cong H$ 保持 Hopf 结构，且由上面同样的乘法、余乘配对检查，这个满射是 Hopf 态射。其核按定义是 $B^\perp$，定理 7.3 说明它是 Hopf 理想。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 余单位在 $x,y$ 上均为零，因此 $\varepsilon(xy)=0$，整个理想也被余单位杀掉。反极给 $S(xy)=(-y)(-x)=xy$，因而保持该主理想。可是
$$
\Delta(xy)=xy\otimes1+x\otimes y+y\otimes x+1\otimes xy .
$$
令 $A=k[x,y]/(xy)$，在 $A\otimes A$ 中首尾两项为零，中间两项 $\bar x\otimes\bar y$ 与 $\bar y\otimes\bar x$ 非零且线性无关：$A$ 有基 $1,x,x^2,\ldots,y,y^2,\ldots$ 的剩余类，这两项是不同的张量基元。即使特征为 $2$，二者之和也非零。所以式 (7.1) 的余乘条件失败。

若要求 $A$ 上的 $\bar x,\bar y$ 都本原，且余乘保乘法，那么零元素 $\bar x\bar y=0$ 的余乘反而会等于这两个非零基元之和，矛盾。需要额外的余乘相容关系，不能只在乘法中删去它们的乘积。

</div>

<div data-mb-solution="ch07-ex06-answer" data-mb-for="ch07-ex06">

**练习 7.6 解。** 由命题 7.8，$H/HK^+$ 的维数是 $12/4=3$，故 $HK^+$ 的维数是 $12-3=9$。若 $K$ 含有一个三维 Hopf 子代数，把自由定理用于 $K$ 和这个子代数，就要求 $3\mid4$，矛盾。若 $g$ 是乘法阶为五的群状元，则 $1,g,g^2,g^3,g^4$ 是五个互异的群状元，第三章定理 3.3 说明它们线性无关。它们的张成在乘法、余乘、单位、余单位和反极下保有群代数的结构，因而是 $H$ 的五维 Hopf 子代数。对它应用整除要求 $5\mid12$，也矛盾。

</div>

<div data-mb-solution="ch07-ex07-answer" data-mb-for="ch07-ex07">

**练习 7.7 解。** 群状元组成群，并且有限维时它们线性无关。记该群为 $G(H)$，则由命题 7.8，$|G(H)|$ 整除 $p$。已知它至少有两个元素，而 $p$ 为素数，故群阶恰为 $p$。任取一个非单位元生成的子群，其阶整除 $p$ 且大于一，所以它生成整个群。$p$ 个不同的群状元线性无关，已构成 $H$ 的一组基。逐个用群状元的乘法、余乘和反极公式核对，$kG(H)\to H$ 是 Hopf 同构。这里没有要求域的特征与 $p$ 不同，关键是群状元线性无关与 Hopf 子代数的维数整除。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解。** 括号为零时，定义关系只要求 $xy=yx$，PBW 基是 $x^a y^b$，故 $U(\mathfrak g)\cong k[x,y]$，其中 $x,y$ 都本原。非零多项式 $f$ 本原当且仅当满足
$$
f(X+X',Y+Y')=f(X,Y)+f(X',Y').
$$
置 $X'=0$、$Y=0$ 给 $f(X,Y')=f(X,0)+f(0,Y')$；所以 $f$ 分解成两个单变量的加法多项式。反过来两个这样的函数相加当然满足上述式子。用第三章定理 3.7 的单变量结论，特征零的本原空间为 $kx\oplus ky$，特征 $p$ 的为
$$
\bigoplus_{j\ge0}kx^{p^j}\ \oplus\ \bigoplus_{j\ge0}ky^{p^j}.
$$
这些直和中的元素只含有限多项；不存在另一个非零常数本原元，因为本原元的余单位为零。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解。** 由 $yx=xy-z$ 与 $z$ 中心，先得
$$
yx^2=(xy-z)x=x(xy-z)-zx=x^2y-2xz.
$$
再左乘 $y$ 得
$$
y^2x^2=(x^2y-2xz)y-2(xy-z)z=x^2y^2-4xyz+2z^2.
$$
所列各项按 $x<y<z$ 有序，整数系数在底域按其特征理解。由 $x,y$ 本原、余乘保乘法，
$$
\Delta(xy)=xy\otimes1+x\otimes y+y\otimes x+1\otimes xy .
$$
反极反转乘法，所以 $S(xy)=S(y)S(x)=yx=xy-z$。这里最后的 $-z$ 来自反极要求反序，而不是余乘展开中的交叉项。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解。** 关系 $hx=x(h+1)$ 给出两式的基础。若已知 $hx^m=x^m(h+m)$，则
$$
hx^{m+1}=x^m(h+m)x=x^{m+1}(h+m+1).
$$
若 $h^m x=x(h+1)^m$，则 $h^{m+1}x=hx(h+1)^m=x(h+1)^{m+1}$。两式在 $m=0$ 时均成立，故归纳完成。

在特征 $p$ 中，第一式给 $hx^p=x^p h$；$x^p$ 显然也与 $x$ 交换，所以它中心。由第二式及 $(h+1)^p=h^p+1$，
$$
(h^p-h)x=x\bigl((h+1)^p-(h+1)\bigr)=x(h^p-h).
$$
它又与 $h$ 交换，所以也是中心元。$x,h$ 都本原，而本原元的 $p$ 次幂仍本原，故 $x^p$ 与 $h^p-h$ 均本原。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解。** Lie 理想条件使投影 $\mathfrak g\to\mathfrak g/\mathfrak a$ 保括号，故用泛性质诱导出保幺代数态射
$$
\Phi:U(\mathfrak g)\longrightarrow U(\mathfrak g/\mathfrak a).
$$
像中包含所有一次生成元，所以满射。两边一次生成元都本原，因此在生成元上可核查 $\Phi$ 保余乘与余单位；由于这些映射是代数同态，检查拓展到全体元素。反极相容性由命题 7.1 自动得到。

先选 $\mathfrak a$ 的基，再添基向量补成 $\mathfrak g$ 的一组有序基。补进来的一组向量在商中给 $\mathfrak g/\mathfrak a$ 的基。PBW 有序字中，凡含有 $\mathfrak a$ 基向量的字都被 $\Phi$ 杀掉，也明显属于 $\iota(\mathfrak a)$ 生成的双边理想；其余有序字则一一送到商代数的一组 PBW 基，像线性无关。因此 $\ker\Phi$ 只由含有 $\mathfrak a$ 基向量的有序字张成，恰好就是所说的双边理想。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解。** 设 $g$ 是群状元，利用 PBW 过滤记其最高长度为 $d$。$\Delta(g)$ 属于张量积的总长度至多 $d$ 的过滤分量；另一方面 $g\otimes g$ 的最高总长度为 $2d$，其最高符号是 $\bar g\otimes\bar g$，其中 $\bar g$ 是 $g$ 的非零最高次符号。域上的两个非零向量的纯张量非零，所以若 $d>0$，$\Delta(g)=g\otimes g$ 会矛盾。故 $d=0$，$g$ 是标量倍单位，而 $\varepsilon(g)=1$ 迫使 $g=1$；$1$ 确实是群状元。

设 $\tau(a\otimes b)=b\otimes a$。$\tau$ 是张量积代数的自同构，因而 $\tau\Delta$ 与 $\Delta$ 都是代数同态。每个一次生成元上，$x\otimes1+1\otimes x$ 在交换两槽后不变，所以全代数上 $\tau\Delta=\Delta$。这只检查余乘的输出；若 $\mathfrak g$ 的某对基向量的括号非零，则 PBW 单射性保证该交换子在 $U(\mathfrak g)$ 中仍非零，故乘法仍可能非交换。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** 给第一组分到的指数 $2$ 可以选零个、一个或两个，指数 $1$ 则选零个或一个；这里不同的选择按分到的部件数计，不给两个 $2$ 编号。得到
$$
\begin{aligned}
\Delta m_{(2,2,1)}={}&1\otimes m_{(2,2,1)}
+m_{(1)}\otimes m_{(2,2)}
+m_{(2)}\otimes m_{(2,1)}\\
&+m_{(2,1)}\otimes m_{(2)}
+m_{(2,2)}\otimes m_{(1)}
+m_{(2,2,1)}\otimes1 .
\end{aligned}
$$
又 $\Delta(e_1)=e_1\otimes1+1\otimes e_1$，两个张量项交换，平方得到
$$
\Delta(e_1^2)=e_1^2\otimes1+2e_1\otimes e_1+1\otimes e_1^2.
$$
但 $\Delta m_{(1,1)}$ 的交叉项是 $e_1\otimes e_1$，系数只有 $1$：原来每个 $x_i x_j$（$i<j$）只数一次。$e_1^2$ 中，两份因子各选同一对不同下标的两种顺序都要算，所以其系数是 $2$；若特征为二，该交叉项便消失。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 比较 $E(-z)H(z)=1$ 的前三次项：
$$
e_1=h_1,\qquad e_2=h_1^2-h_2,\qquad e_3=h_1^3-2h_1h_2+h_3.
$$
由于反极反乘且本代数交换，有
$$
S(f)=-e_1e_2+e_3=-h_1h_2+h_3=-f.
$$
乘开 $\Delta(h_1)\Delta(h_2)$，再减 $\Delta(h_3)$，其中交叉项 $h_1\otimes h_2$ 与 $h_2\otimes h_1$ 相消，故
$$
\widetilde\Delta(f)=h_1^2\otimes h_1+h_1\otimes h_1^2.
$$
两项各非零（$h_1$ 是多项式生成元），且双次数不同，故无论何种特征都不相消。因此 $f$ 不是本原元，说明只满足 $S(f)=-f$ 并不够。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 由式 (9.3) 依次得到
$$
p_1=h_1,\qquad p_2=2h_2-h_1^2,\qquad
p_3=3h_3-3h_1h_2+h_1^3.
$$
所以
$$
\begin{aligned}
p_4&=4h_4-p_1h_3-p_2h_2-p_3h_1\\
   &=4h_4-4h_1h_3-2h_2^2+4h_1^2h_2-h_1^4.
\end{aligned}
$$
若特征为二，只有 $-h_1^4=h_1^4$ 留下。此时在张量代数里，$h_1\otimes1$ 与 $1\otimes h_1$ 交换，故它们的和平方时交叉项消失。再平方一次，就有
$$
\Delta(h_1^4)=(h_1\otimes1+1\otimes h_1)^4
=h_1^4\otimes1+1\otimes h_1^4.
$$
它非零且本原，与 $p_4$ 的结论吻合。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 记限制映射为 $\rho_N$。$e_j$ 对 $j>N$ 限制为零，而前 $N$ 个 $e_j$ 在 $N$ 变量的对称多项式环中仍代数独立且生成，已由定理 9.2 的有限变量证明核实。故核正是 $(e_{N+1},e_{N+2},\ldots)$。若这个核是余理想，则对任一核元，余乘施加 $\rho_N\otimes\rho_N$ 后必须为零。可是
$$
(\rho_N\otimes\rho_N)\Delta(e_{N+1})
=\sum_{a=1}^{N}\rho_N(e_a)\otimes\rho_N(e_{N+1-a})
$$
含有非零项 $\rho_N(e_1)\otimes\rho_N(e_N)$，且它的双次数只出现一次，不会被另项抵消，故并不为零。于是 $\rho_N$ 不能把拆分余乘传到这个商：若有相容余乘，左侧应是零元素的余乘，造成矛盾。问题不是有限变量多项式不能相乘，而是分别评估两份变量不等于事先把总变量数截到 $N$。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** $e_p=m_{(1^p)}$ 的交叉项包含 $e_1\otimes e_{p-1}$，系数为 $1$，因此不本原。另一方面，$e_1^p=p_1^p=p_p$，因为特征 $p$ 时求 $p$ 次幂对交换环的和可逐项展开而无交叉项；按命题 9.5，$p_p$ 是非零本原元。

若 $h_p$ 是幂和的多项式，取右侧权重为 $p$ 的齐次部分即可得到仍等于 $h_p$ 的表达式。此部分只用 $p_1,\ldots,p_p$。其中 $p_p$ 可换成 $p_1^p$，而由式 (9.3)，各 $p_j$（$j<p$）是 $h_1,\ldots,h_j$ 的多项式：将 $p_j$ 单独留在右侧，递推消去较低指标即可。于是 $h_p$ 会属于 $k[h_1,\ldots,h_{p-1}]$，与定理 9.2 的代数独立性矛盾。这里比较的是幂和能否**代数生成**，并没有改变本原元作为向量空间的基。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 题解。** 将右列的 $2$ 插入左列 $(1,2)$ 的前面、中间、末尾，依次给 $(2,1,2),(1,2,2),(1,2,2)$。中间和末尾的输出相同，但下标选择不同，要算两次。若右列的 $2$ 与左列的第一部件共用下标，就得到 $(3,2)$；若和第二部件共用，就得到 $(1,4)$。因此
$$
M_{(1,2)}M_{(2)}
=M_{(2,1,2)}+2M_{(1,2,2)}+M_{(3,2)}+M_{(1,4)}.
$$
前三个严格插入选择给右侧前两种形式，最后两项是合并。在特征二时只有 $2M_{(1,2,2)}$ 消失。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 题解。** 割开指数列的四处给出
$$
\Delta M_{(1,2,1)}
=1\otimes M_{(1,2,1)}+M_{(1)}\otimes M_{(2,1)}
+M_{(1,2)}\otimes M_{(1)}+M_{(1,2,1)}\otimes1.
$$
倒序仍是 $(1,2,1)$；粗化是 $(1,2,1),(3,1),(1,3),(4)$，所以反极为这四个对应基元之和的相反数。为直接检验卷积消去，式 (10.6) 另给 $S(M_{(1)})=-M_{(1)}$、$S(M_{(1,2)})=M_{(2,1)}+M_{(3)}$。故左卷积相加得
$$
\begin{aligned}
&m(S\otimes\operatorname{id})\Delta M_{(1,2,1)}\\
&=M_{(1,2,1)}-M_{(1)}M_{(2,1)}
 +(M_{(2,1)}+M_{(3)})M_{(1)}
 -M_{(1,2,1)}-M_{(3,1)}-M_{(1,3)}-M_{(4)}\\
&=M_{(3)}M_{(1)}-M_{(3,1)}-M_{(1,3)}-M_{(4)}
=0.
\end{aligned}
$$
倒数第二步用交换性，最后一步用两个单部件列的合并洗牌。余单位在该正权重上为零，确实得到需要的值。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 题解。** 式 (10.5) 给 $\Delta\mathbf H_2=\mathbf H_2\otimes1+\mathbf H_1\otimes\mathbf H_1+1\otimes\mathbf H_2$，$\mathbf H_1$ 本原。保持张量中各边的乘法先后次序展开：
$$
\begin{aligned}
\Delta(\mathbf H_2\mathbf H_1)={}&
\mathbf H_2\mathbf H_1\otimes1+1\otimes\mathbf H_2\mathbf H_1\\
&+\mathbf H_2\otimes\mathbf H_1+\mathbf H_1\otimes\mathbf H_2\\
&+\mathbf H_1^2\otimes\mathbf H_1+\mathbf H_1\otimes\mathbf H_1^2.
\end{aligned}
$$
若交换两因子的输入次序，四个交叉项仍是以上四项：它们每边只乘到了单位或同一个 $\mathbf H_1$；仅两端的 $\mathbf H_2\mathbf H_1$ 换成 $\mathbf H_1\mathbf H_2$。故相减时交叉项完全消失，交换子本原。又 $S(\mathbf H_1)=-\mathbf H_1$、$S(\mathbf H_2)=-\mathbf H_2+\mathbf H_1^2$，因此
$$
S(\mathbf H_2\mathbf H_1)
=S(\mathbf H_1)S(\mathbf H_2)
=\mathbf H_1\mathbf H_2-\mathbf H_1^3.
$$
换回乘法输入方向就不能得到这一项的正确字序。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 题解。** 正权重的单部件列只有首尾切口，因此 $M_{(n)}$ 是本原元。反过来，设某个本原元在长度至少二的 $\alpha$ 上有系数 $c_\alpha$。比较它的余乘在基向量
$$
M_{(\alpha_1)}\otimes M_{(\alpha_2,\ldots,\alpha_{\ell(\alpha)})}
$$
上的系数。这对基向量只由将 $\alpha$ 在第一部件之后切开得到，故系数正是 $c_\alpha$。本原等式要求所有这种交叉项系数为零，所以 $c_\alpha=0$。比较权重零的分量，常量本原元也只能为零（其常值必须等于自身的两倍）。所以本原空间由 $M_{(n)}$（$n\ge1$）张成且这组向量独立。按式 (10.2)，嵌入的幂和 $p_n$ 恰为 $M_{(n)}$，因此更大的代数没有增加本原元。这与对称函数那边的证明不同之处只是唯一复原原基元的操作：这里用两列串接，那里用多重集并。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 题解。** 权重三的基按式 (10.5) 可取 $\mathbf H_3,\mathbf H_2\mathbf H_1,\mathbf H_1\mathbf H_2,\mathbf H_1^3$。令
$$
U=\mathbf H_2\otimes\mathbf H_1+\mathbf H_1\otimes\mathbf H_2,\qquad
V=\mathbf H_1^2\otimes\mathbf H_1+\mathbf H_1\otimes\mathbf H_1^2 .
$$
$U,V$ 含不同的张量基向量，因此线性独立。四个基元的约化余乘依次是 $U,U+V,U+V,3V$；最后一式由对 $\Delta\mathbf H_1$ 取三次幂展开。若相应系数为 $a,b,c,d$，本原条件正是 $a+b+c=0$、$b+c+3d=0$。取 $b,d$ 自由，再用 $c=-b-3d$、$a=3d$，得到在所有特征都有效的一组基
$$
\mathbf H_2\mathbf H_1-\mathbf H_1\mathbf H_2,\qquad
3\mathbf H_3-3\mathbf H_1\mathbf H_2+\mathbf H_1^3 .
$$
在特征三时第二项就是 $\mathbf H_1^3$，没有因除法而丢失。交换商杀掉第一个交换子，把第二项送到 $3h_3-3h_1h_2+h_1^3=p_3$，等号来自式 (9.3) 或练习 9.3 的逐阶式。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 题解。** 链的切点由到下端的距离 $j=0,\ldots,r$ 标记，因此 $\Delta C_r=\sum_{j=0}^r C_j\otimes C_{r-j}$，其中 $C_0=1$。$m\ge1$ 时，弱链等价于把总距离 $r$ 分配成 $m$ 个非负增量，故 $F_{C_r}(m)=\binom{m+r-1}{r}$，也作为多项式涵盖 $m=0$。代 $m=-1$ 得：$r=0$ 时为 $1$；$r=1$ 时为 $-1$；$r\ge2$ 时 $\binom{r-2}{r}=0$。对 $C_2$，唯一的两段严格切分经过中间点，因而 $S(C_2)=-C_2+C_1^2$。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 题解。** 布尔格的下区间是切点集合上的子集格，上区间对应其补集。按切点大小合并：
$$
\Delta B_d=\sum_{j=0}^d \binom dj B_j\otimes B_{d-j}.
$$
$B_d=C_1^d$，且 $S(C_1)=-C_1$，故由反极反乘法性 $S(B_d)=(-1)^d B_d$。另一方面，每个底层元素各自选择首次进入弱链的那一步，编号可取 $1,\ldots,m$；一旦加入便永不离开，所以 $F_{B_d}(m)=m^d$。$d=0$ 时由空选择得到常数多项式 $1$。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 题解。** 两个原子各有下区间 $C_1$ 和上区间 $C_2$；唯一余原子 $c$ 的下区间是 $B_2$，上区间是 $C_1$。所以
$$
\Delta\langle P\rangle=1\otimes\langle P\rangle+
\langle P\rangle\otimes1+2C_1\otimes C_2+B_2\otimes C_1.
$$
$C_1\otimes B_2$ 的系数为零，而交换两输出后为一，故不余交换。递推 $\mu_P(0,0)=1$、$\mu_P(0,a)=\mu_P(0,b)=-1$、$\mu_P(0,c)=-(1-1-1)=1$，最终 $\mu_P(0,1)=-(1-1-1+1)=0$。反极方面，严格链有一段一条、两段三条、三段两条；对应
$$
S(\langle P\rangle)
=-\langle P\rangle+2C_1C_2+B_2C_1-2C_1^3
=-\langle P\rangle+2C_1C_2-C_1^3.
$$
对每个类取 $\zeta=1$ 再得 $-1+2-1=0$。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 题解。** 有一条从最小元直接到最大元的一段严格链，$d$ 条必经一个中间点的两段严格链，不存在其他长度的严格链。故
$$
F_{M_d}(t)=t+d\binom t2,\qquad F_{M_d}(-1)=-1+d.
$$
反极为 $-\langle M_d\rangle+d C_1^2$，取 $\zeta$ 恰为 $d-1$。当 $\hat0=\hat1$ 时，零段链的唯一个点同时是起点与终点，故一点偏序的 $c_0=1$；$M_d$ 的两端不同，零段不可能到达，故 $c_0=0$。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 题解。** 积偏序上的一条弱链等价于两坐标的两条弱链，二者段数同为 $m$，所以
$$
F(m)=\binom{m+r-1}{r}m^d.
$$
两边都是参数的多项式，代入 $-m$，用 $\binom{-m+r-1}{r}=(-1)^r\binom mr$（展开分子的 $r$ 个因子即可），得
$$
F(-m)=(-1)^{r+d}\binom mr m^d .
$$
$m\ge1$ 时，绝对值为零当且仅当 $m<r$。正常弱链可在一步越过多条覆盖，所以即使 $m<r$，$F(m)$ 仍为正数；负参数公式却要求从 $m$ 个位置选出 $r$ 个不同位置，位置不足便归零。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** 在四种子集大小中，空集和全集给出端点项，一点集和两点集各有三个，因此
$$
\Delta\langle K_3\rangle=1\otimes\langle K_3\rangle+\langle K_3\rangle\otimes1
+3\langle K_1\rangle\otimes\langle K_2\rangle
+3\langle K_2\rangle\otimes\langle K_1\rangle.
$$
在边子集容斥中，空边集给 $p_1^3$，三种单边给 $-3p_2p_1$；三个双边子图均连通，给 $3p_3$，全集也是连通的却带负号，给 $-p_3$。故 $X_{K_3}=p_1^3-3p_2p_1+2p_3$，$P_{K_3}(t)=t^3-3t^2+2t=t(t-1)(t-2)$。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** $P_3$ 有两条边，空集给 $p_1^3$，任一单边给 $-p_2p_1$，双边集连通给 $p_3$，故
$$
X_{P_3}=p_1^3-2p_2p_1+p_3,\qquad P_{P_3}(t)=t(t-1)^2.
$$
把路径再加上连接两端点的边便得到三角形。路径比三角形多出来的恰是两端点同色、中央异色的方案；选端点色有 $t$ 种，选中央色有 $t-1$ 种，所以差为 $t(t-1)$，也与两多项式相减一致。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 若原边 $e\notin A$ 但两端在 $(V,A)$ 中已连通，那么取其中一条简单路径再加 $e$ 便是森林中的环，矛盾。故所有 $A$ 都闭，格恰是 $E(G)$ 的布尔格。由练习 11.2，$\mu(0,F)=(-1)^{|F|}$，且在布尔格中 $r(F)=|F|$，因此
$$
\chi_{L(G)}(t)=\sum_{j=0}^{|E|}\binom{|E|}{j}(-1)^j t^{|E|-j}=(t-1)^{|E|}.
$$
定理 12.4 给 $P_G(t)=t^{c(E)}(t-1)^{|E|}$，也包括无边森林。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 边数为零、一、二时都闭：一条未选边若已接通，必须通过另三条边从环的另一侧绕过去，至少需要三条已选边。任三条边形成连通生成子图，闭包就是四条边的全集。因此秩 $0,1,2,3$ 的平坦集个数分别为 $1,4,6,1$，对应的 $\mu(0,F)$ 分别为 $1,-1,1,-3$。其中秩二以下和布尔格一样，顶层由
$$
\mu(0,E)=-(1+4(-1)+6\cdot1)=-3
$$
得出。因此 $\chi_{L(C_4)}(t)=t^3-4t^2+6t-3$。图连通，乘上 $t$ 得 $P_{C_4}(t)=t^4-4t^3+6t^2-3t$。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 先任取 $G-e$ 的无环定向。若已有从 $u$ 到 $v$ 或从 $v$ 到 $u$ 的有向路，只能沿这条路的方向添回边；反过来会产生环。两种方向的路不可能同时有。若两端点之间没有任一方向的有向路，两种添回都不会产生环。因此 $a(G)=a(G-e)$ 加上 $G-e$ 中两端点之间无有向路的定向数。

这些额外定向与 $G/e$ 的无环定向一一对应：收缩 $u,v$ 时，若共同邻点的两条边方向彼此不一致，就已有一条长度为二的端点有向路，故合并重边的方向一致；收缩后若有有向环，要么原图已有环，要么这个环经过合并点，拆开它就给出一条端点间有向路或原图中的有向环。都不允许。反过来，把收缩图定向按同一方向恢复给各原边；若恢复后有环或端点间有向路，它们会在收缩图中形成非空闭有向步行，而这种步行必含有向环（沿第一个重复顶点截取），故也不可能。于是额外定向数为 $a(G/e)$。

合法赋色则按 $G-e$ 中 $u,v$ 异色或同色分为两部分，给 $P_G(t)=P_{G-e}(t)-P_{G/e}(t)$；这是对任意正整数色数的等式，故是多项式恒等式。代 $t=-1$ 后乘 $(-1)^{|V(G)|}$，利用收缩少一个顶点，递推的减号变为加号。无边图上乘积为 $(-1)^n(-1)^n=1$，即唯一的空定向；按边数归纳，两种递推给相同数值。对 $C_4$，$P_{C_4}(-1)=1+4+6+3=14$。这也等于 $2^4$ 个定向删掉两个沿整环一致转向的定向。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 解答。** 对迭代余乘，每个本原变量独立选择放在哪个张量槽，$J$ 去掉含单位槽的项。因此 $J^{*1}(xyz)=xyz$；两槽须都非空，三个变量的分配有 $2^3-2=6$ 种，每项在交换乘法下乘回 $xyz$，所以 $J^{*2}=6xyz$；三槽须恰各一变量，有 $3!=6$ 种，所以 $J^{*3}=6xyz$。更多槽一定有空槽。故 $e(xyz)=(1-6/2+6/3)xyz=0$。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 解答。** $J^{*2}(xy)=xy+yx$，$J^{*2}(yx)$ 也是同一和式，更高项全为零。所以 $e(xy)=(xy-yx)/2$、$e(yx)=(yx-xy)/2$，且 $e(x)=x,e(y)=y$。由于 $xy,yx$ 是两个不同的张量字，$e(xy)\ne xy=e(x)e(y)$，故不是代数同态；但由定理 13.1，它仍保持每个本原输出不变，因而是线性投影。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 解答。** 两种迭代余乘在 $z$ 上都给三个只含一个 $z$ 的项，加上 $x\otimes y\otimes1+x\otimes1\otimes y+1\otimes x\otimes y$，故相等；在 $x,y$ 上由本原性成立，再乘法延拓即余结合。这个连通分次双代数有第四章的反极。$J^{*2}(z)=xy$，更高卷积幂为零，故 $e(z)=z-xy/2$。它的约化余乘为 $(x\otimes y-y\otimes x)/2$，非零，因为 $x,y$ 线性独立。这里 $\Delta z$ 已表明不余交换，故本原像结论确会失败。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 解答。** 若 $g$ 群状且常数项为一，本章证明 $\log g$ 本原。按总次数分解，完备级数的每个齐次分量都须本原；第三章证明零特征的一元多项式中只有一次方向本原，故 $\log g=ax$。于是 $g=\exp(ax)$。反向任何 $a\in k$ 的 $\exp(ax)$ 都因 $ax$ 本原而群状，且指数常数项为一。无限和按次数读，通常不落在未完备的 $k[x]$ 中。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 解答。** 因 $\phi$ 保余单位和单位，有 $\phi J_H=J_{H'}\phi$。对任何 $m$，在 $\phi J_H^{*m}$ 中先写成迭代余乘、各槽应用 $J_H$、再乘法，随后用 $\phi$ 保乘积，把 $\phi$ 移到每一槽；再用上式替换，并利用 $\phi$ 保余乘，得到 $J_{H'}^{*m}\phi$。因为 $\phi$ 保分次，各级数在两边逐次数都是有限和，按 (13.1) 加权求和即得。全程不需余交换；余交换用于证明 $e$ 的像本原，不用于映射自然性。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 解答。** $\log h_H=\sum_{j\ge1}t^j/j+\sum_{j\ge1}t^{3j}/j$，故 $a_n=n[t^n]\log h_H=1+3\mathbf 1_{\{3\mid n\}}$。显然 $p_1=1,p_3=1$ 且其他为零时有 $\sum_{d\mid n}d p_d=a_n$，由反演即为唯一答案。具体 $a_3=4$，所以 $3p_3=a_3-a_1=3$；$a_6=4$，而 $p_1+2p_2+3p_3=4$，故 $p_6=0$。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 解答。** 取 $m=2$，公式依次给 $p_1=2,\ p_2=(4-2)/2=1,\ p_3=(8-2)/3=2,\ p_4=(16-4)/4=3$。次数二可取 $[x,y]=xy-yx$。次数三取
$$
[x,[x,y]]=x^2y-2xyx+yx^2,\qquad
[y,[x,y]]=2yxy-y^2x-xy^2 .
$$
它们是本原元的交换子，且分别只有“两个 $x$、一个 $y$”与“一个 $x$、两个 $y$”的字，彼此支撑不交。两者又都非零，故线性独立；由维数已知正好是基。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 解答。** 若 $\phi$ 不单射，取一个最小内部次数 $d$ 的非零齐次核元 $u$；$d>0$，因为次数零的一维基 $1$ 被送到 $1$。约化余乘只含两边次数均严格低于 $d$ 的项，由 $\phi$ 保余乘且 $\phi(1)=1$，它在 $\phi\otimes\phi$ 下映为零。但各低次分量的 $\phi$ 单射，域上张量仍单射，所以 $\widetilde\Delta u=0$。故 $u$ 本原，违背在本原空间上单射。这里只用次数和张量单射，无须乘法、余交换性或特征零。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 解答。** 原多项式 Hopf 代数的反极满足 $S(x)=-x$，故 $S(x^p)=(-x)^p$ 仍在 $(x^p)$，并且整个理想在其下稳定。商里基为 $1,x,\ldots,x^{p-1}$。任何次数 $2\le d<p$ 的项 $c x^d$ 在双次数 $(1,d-1)$ 给系数 $cd$；因 $d$ 在域里非零，若 $c\ne0$ 则该约化余乘项不为零。不同 $d$ 给不同总次数，故不能互相抵消。常数方向也不是本原，所以唯有 $kx$。自然包络映射在 $X$ 方向单射，而第一条核关系为次数 $p$ 的 $X^p$；在正特征的未截断包络代数里，$X^p$ 本身也本原，只不过不是最初一维 Lie 代数的方向。这正是定理 14.1 的零特征识别步骤不能照抄的原因。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 解答。** 由定理 14.1，$H\cong U(\mathfrak p)$。若 $\mathfrak p$ 有非零元 $x$，把它编入一组基，PBW 表明 $1,x,x^2,\ldots$ 全线性独立，因此 $H$ 无穷维，矛盾。所以 $\mathfrak p=0$，$H=U(0)=k$。非平凡有限群的群代数含不同于单位的群状元；第十三章已证明普通的连通分次直和中没有这种元。因此该群代数不可能有这里要求的连通非负分次，并不违反结论。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 解答。** 对群元素 $y\in G$，(15.2) 的右边为 $y\,\delta_g(y)$，也等于 $\delta_g(y)g$，所以 $\rho(\delta_g)=\delta_g\otimes g$。$S(h)=h^{-1}$，而 $\delta_g(yh^{-1})$ 在且仅在 $y=gh$ 时为 $1$，因此 $\delta_g\cdot h=\delta_{gh}$。余不变条件只允许顶点 $e$ 处的基函数，故积分线为 $k\delta_e$。同构在基上把 $\delta_e\otimes h$ 送到 $\delta_h$，逆把 $\delta_h$ 送回 $\delta_e\otimes h$。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 解答。** $\operatorname{ev}_g*\operatorname{ev}_h=\operatorname{ev}_{gh}$，因为 $k^G$ 的余乘按群乘法求值。于是任一 $\operatorname{ev}_g$ 卷积左乘于 $\lambda$ 都只重排求和，而 $\varepsilon_{H^*}(\operatorname{ev}_g)=\operatorname{ev}_g(1)=1$，所以 $\lambda$ 满足积分条件。用 $H$ 的点函数基 $\{\delta_x\}$，有 $\lambda(\delta_x\delta_y)=1$ 当 $x=y$，否则为零，配对矩阵为单位矩阵。$\lambda(1_H)=|G|\cdot1_k$ 在所述特征下为零，只是单位元处的一个值，不改变该矩阵可逆性。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 解答。** 在 $k[x]$ 中，$\Delta(x)=x\otimes1+1\otimes x$，两项交换。特征为 $p$，故 $\Delta(x^p)=x^p\otimes1+1\otimes x^p$；而 $\varepsilon(x^p)=0$，$S(x^p)=(-x)^p$ 也在 $(x^p)$ 中，所以余乘、余单位及反极下传到商。对 $H$，积分条件只须检查生成元 $x$，即 $x\Lambda=0$，幂基说明其解空间是 $k x^{p-1}$，交换性使左右一致。

令 $\lambda$ 取 $x^{p-1}$ 的系数。对 $0\le n<p$，
$$
(\operatorname{id}\otimes\lambda)\Delta(x^n)
=\sum_{i=0}^{n}\binom ni x^i\lambda(x^{n-i})
=\begin{cases}1,&n=p-1,\\0,&n<p-1.\end{cases}
$$
这恰是 $\lambda(x^n)1$，所以 $\lambda$ 为左积分。配对 $\lambda(x^ix^j)$ 在 $i+j=p-1$ 时为 $1$，其他为零，故其矩阵是反对角线上的置换矩阵。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 解答。** 若 $\Lambda_H,\Lambda_K$ 分别是非零左积分，则 $(h\otimes k)(\Lambda_H\otimes\Lambda_K)=\varepsilon_H(h)\varepsilon_K(k)(\Lambda_H\otimes\Lambda_K)$；纯张量张成代数，故乘积张量是非零左积分。由定理 15.3 左积分线只有一维，因此它生成全线。类似地，在同构 $(H\otimes K)^*\simeq H^*\otimes K^*$ 下，卷积乘法分量化，所以 $\lambda\otimes\nu$ 是非零左积分。乘积配对在纯张量上为
$$
B(h\otimes k,h'\otimes k')=\lambda(hh')\nu(kk').
$$
一方面对 $H\otimes K$ 应用定理 15.3 就知非退化；另一方面在各自的基上，其矩阵是两个可逆配对矩阵的 Kronecker 积，逆为对应逆矩阵的 Kronecker 积，也直接证明非退化。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 解答。** 若 $\Lambda=\sum_g a_g g$ 非零且为左积分，则由 $\varepsilon(h)=1$ 得 $h\Lambda=\Lambda$ 对所有 $h\in G$ 成立。因此 $a_{hg}=a_g$。一旦某处系数非零，它的所有左移处也非零；左乘作用可达整个 $G$，故支撑必须是无限集。通常的群代数只允许有限线性组合，矛盾。有限群时支撑全群的和确实是合法元素；无限群时是有限支撑条件不允许同样的求和，而不是左平移不变的等式本身改变了。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**练习 16.1 解答。** 此时 $\Delta(g)=g\otimes g$，$S(g)=g^{-1}$，归一化积分为 $\Lambda=|G|^{-1}\sum_g g$，故
$$
P(v)=|G|^{-1}\sum_{g\in G} g\cdot f(g^{-1}\cdot v).
$$
要证 $P(h\cdot v)=h\cdot P(v)$，在左边将 $g=hq$ 换元为 $q\in G$，内侧 $g^{-1}h=q^{-1}$，外侧 $g=hq$，从而恰得到右边。若 $|G|=0$ 于 $k$，未归一化积分和的余单位为零。第十五章由左平移不变性已说明左积分都是这个和的标量倍，所以任何积分的余单位均为零，无法归一化。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**练习 16.2 解答。** 函数代数的归一化积分是 $\delta_e$。由于 $gh=e$ 当且仅当 $h=g^{-1}$，
$$
\Delta(\delta_e)=\sum_{g\in G}\delta_g\otimes\delta_{g^{-1}},\qquad
S(\delta_{g^{-1}})=\delta_g .
$$
所以 $P(v)=\sum_g\delta_g f(\delta_g v)$。若 $v\in V_a$，只有 $g=a$ 的输入分量保留，故 $P(v)=\delta_a f(v)$，即把 $f$ 的输出投回 $V_a$；因 $\delta_a$ 是正交幂等元，这也是逐分量平均的准确解释。该式没有除以群阶，归一化依赖的是 $\varepsilon(\delta_e)=1$，所以特征整除群阶时同样可用。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3 解答。** 两基向量上皆有 $g^2=I$、$x^2=0$；在 $u$ 上，$gxu=-v=-xgu$，在 $v$ 上两边均为零，故满足定义关系。$kv$ 对 $g,x$ 都稳定。任一线性补空间必须有生成向量 $u+a v$，但 $x(u+a v)=v$ 不在这条线里，所以没有 $H_4$-模补空间。它直接展示了 $H_4$ 不半单，与积分不能归一化的判定一致。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4 解答。** 从 $S(x)=-gx$ 与反乘法得到
$$
S(gx)=S(x)S(g)=-gxg=x .
$$
所以 $S(\Lambda_\ell)=S(x+gx)=-gx+x=\Lambda_r$，而 $S(\Lambda_r)=S(x-gx)=-gx-x=-\Lambda_\ell$。此外 $S^2(g)=g$，$S^2(x)=S(-gx)=-x$，故反极互换左右积分线，但 $S^2$ 在整个代数上并非恒等（因特征不为 $2$）。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**练习 16.5 解答。** 在 $H=k[x]/(x^p)$ 中，左积分由 $x^{p-1}$ 生成，余单位 $\varepsilon(x^{p-1})=0$，故 $H$ 不半单。其对偶的左积分泛函是取 $x^{p-1}$ 系数；对偶 Hopf 代数的余单位为在 $1_H$ 处取值，而该泛函在 $1_H$ 上为零。因此 $H^*$ 同样不能归一化积分，也不半单。相比之下，$k^G$ 的左积分是 $\delta_e$，其余单位值是 $1$，故即便特征整除 $|G|$，$k^G$ 仍半单。关键是各自的积分被各自的余单位测出的值，不是维数在 $k$ 中是否为零。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** 标准形的乘法给
$$
(g^2x)(gx)=\zeta^{-1}x^2,\qquad
(gx)(g^2x)=\zeta^{-2}x^2.
$$
两项的 $g$ 指数和都为三，故回到零，但移动的次数分别是一遍和两遍，两个系数不同。令 $A=x\otimes1,B=g\otimes x$。平方的混合项为 $AB+BA=(1+\zeta)AB$，而 $AB=xg\otimes x=\zeta^{-1}gx\otimes x$。故标准形是
$$
\Delta(x^2)=x^2\otimes1+(1+\zeta^{-1})\,gx\otimes x+g^2\otimes x^2 .
$$
这里 $1+\zeta^{-1}$ 非零；混合项在立方展开时才全消失。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** $S^2$ 为代数自同构，在 $g$ 上是恒等，在 $x$ 上乘 $\zeta^{-1}$。所以对任意非负整数 $m$，
$$
S^{2m}(g^a x^r)=\zeta^{-mr}g^a x^r.
$$
$n=4$ 时 $\zeta^2$ 的阶为二，因而 $\zeta^{-2}=-1$ 且不等于 $1$。取 $m=2,r=1$ 得 $S^4(x)=-x\ne x$。取 $m=4$ 后所有标量都是 $1$，故 $S^8$ 固定整个基，进而是恒等。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** $n=3$ 时
$$
\Lambda_{\mathrm L}=x^2+gx^2+g^2x^2,\qquad
\Lambda_{\mathrm R}=x^2+\zeta gx^2+\zeta^2g^2x^2 .
$$
右乘 $g$ 要移过 $x^2$，系数乘 $\zeta^{-2}=\zeta$ 且 $g$ 指数加一，所以 $\Lambda_{\mathrm L}g=\zeta\Lambda_{\mathrm L}$。左乘 $g$ 不需移过 $x^2$，只使右积分的系数循环移位，得到 $g\Lambda_{\mathrm R}=\zeta^{-1}\Lambda_{\mathrm R}$。因此这两个指定的乘法都不让向量保持不变；积分的正确不变方向是相反的，即 $g\Lambda_{\mathrm L}=\Lambda_{\mathrm L}$ 及 $\Lambda_{\mathrm R}g=\Lambda_{\mathrm R}$。余单位把每个带 $x^2$ 的项送零，两条积分线中任何元素都不能归一化成余单位取值 $1$。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** $\lambda_{\mathrm R}$ 只在 $x^{n-1}$ 上取值 $1$。对基元 $g^a x^r$，只有 $a=-1$（模 $n$）、$r=n-1$ 时，左乘 $g$ 后才取非零值 $1$；右乘时还多出 $\zeta^{-(n-1)}=\zeta$，所以 $\nu_{\mathrm R}(g)=\zeta^{-1}g$。对 $x$，只有 $a=0,r=n-2$ 时可能非零，移动 $x$ 经过 $g^0$ 不生标量，因而 $\nu_{\mathrm R}(x)=x$。这确是自同构，生成元上的配对等式可如命题 17.3 一样反复应用，故成立于全部元素。配对非退化，因为右基配对把 $(a,r)$ 送到 $(-a,n-1-r)$，且系数从不为零。它仍不对称，例如对 $g,g^{-1}x^{n-1}$ 交换相乘，两个值恰是 $1,\zeta$。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 余乘保持按 $x$ 次数相加得到的总次数。若群状 $h$ 的最高次数份有次数 $d>0$，则 $h\otimes h$ 有非零的双次数 $(d,d)$ 项，总次数 $2d$，而 $\Delta(h)$ 中没有这种项。故 $h=\sum_b c_b g^b$。$\Delta(h)$ 没有两指数不等的张量基项，而 $h\otimes h$ 的这些系数是 $c_b c_c$，故最多一项非零；余单位取值 $1$ 使该系数为 $1$。各 $g^b$ 满足群状定义。

对所求 $y$，等式在每个总次数分别成立。若 $2\le r<n$，对任何 $g^b x^r$，双次数 $(r-1,1)$ 的项为非零标量倍的 $g^{b+1}x^{r-1}\otimes g^b x$，因为展开系数 $[r]_\zeta$ 非零。随着 $b$ 改变这些都是不同的标准基项，所以不能相互抵消；而右边没有双次数两侧都正的项。故 $y$ 只可能含零次、一次两部分。

零次比较对角张量项，除 $1$ 与 $g^a$ 以外的 $g^b$ 均不能有系数，且两者的系数之和必须为零。若 $a=0$，只可能为 $c\,1$，代入得到 $c=2c$，所以 $c=0$。因此零次解是 $k(1-g^a)$。一次用
$$
\Delta(g^b x)=g^b x\otimes g^b+g^{b+1}\otimes g^b x.
$$
双次数 $(1,0)$ 迫使 $b=0$，再比较 $(0,1)$，仅当 $a=1$ 才允许 $x$ 的系数非零。因此全部解是 $k(1-g^a)$，以及在 $a=1$ 时额外直和的一条 $kx$。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解。** 第 $\ell$ 层的各个权按分次维数相减得到。$F_1/F_2$ 向量为 $(0,1,1,0)$，给权 $1,2$ 的两条长度一串。$F_2/F_3$ 为 $(1,0,0,0)$，给末端权 $0$ 的长度二串，其起点是 $0-1=3$。$F_3/F_4$ 为 $(0,1,0,0)$，给末端权 $1$ 的长度三串，其起点是 $1-2=3$。再无更长串。因此全模为
$$
L_1\oplus L_2\oplus U(3,2)\oplus U(3,3),
$$
维数为 $1+1+2+3=7$，也等于 $\sum_\ell\dim F_\ell=4+2+1$。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解。** 起点 $v_0$ 生成全源模，其像必须为目标权 $a$ 的向量。由于 $m\le n$，目标各位置权都不同，因此至多存在一个 $j$ 满足 $0\le j<m$ 且 $b+j=a$（模 $n$）。若无此 $j$，Hom 为零；若有，$v_0$ 可送到该位置的任意倍数，前提是 $x^\ell$ 杀掉该位置，等价于 $j+\ell\ge m$。这个条件足够，因为后续各位置的像由 $x$ 逐次决定，权关系同时满足。因此 Hom 的维数在条件均满足时为一，否则为零。

$U(4,2)\to U(2,4)$ 中 $j=2$ 且 $j+\ell=4$，所以维数一；非零箭头把源模认作目标的末两位置。反向时目标只有权 $4,0$，未包含源起点权 $2$，所以 Hom 为零。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解。** $P_1$ 中三个位置的权为 $1,2,0$。满射保留前两个位置并杀掉最后一个，因而核为 $L_0$。若作为 $H$ 模分裂，则 $P_1$ 是 $L_0\oplus U(1,2)$，这会使 $\ker x$ 至少有两维；但在 $P_1$ 上核恰为最后一条线。因此不分裂。作为向量空间却可以把 $U(1,2)$ 的两基元送到 $P_1$ 的前两位置，给出线性截面。它不与 $x$ 交换，因为第二位置在商中下一步为零，但在 $P_1$ 中下一步正是第三位置。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解。** 起点总权为 $2+4=1$（模五），两步规则给
$$
U(2,2)\otimes U(4,3)\cong U(1,4)\oplus U(2,2).
$$
用题中所给基，$X^3r_0=\zeta^4[3]_\zeta s_2$，系数非零，$X^4r_0=0$。另一条起点是 $z=s_0-\zeta^4 r_1/(1+\zeta)$，权为 $2$。因为 $X^2s_0=\zeta^6 s_2$ 且 $X^2r_1=\zeta^2[2]_\zeta s_2$，所以 $X^2z=0$。另一方面 $Xz$ 有非零的 $r_2$ 分量，因此它确是长度二串，末端不与第一串末端重合。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解。** 先用长度二尚未达到截断边界，得到 $U(0,2)\otimes U(0,2)\cong P_0\oplus L_1$。由余乘的结合性，把最后两因子先这样结合，再用左边的 $U(0,2)$ 分别张量这两项。右边成为 $P_0=U(0,3)$ 的那一项必须用 (18.3)，得到 $P_0\oplus P_1$；若继续用 (18.2) 会写出不允许的长度四串。另一项 $U(0,2)\otimes L_1\cong U(1,2)$。因此总分解为
$$
P_0\oplus P_1\oplus U(1,2).
$$
前两项投射，后一项不投射；维数 $3+3+2=8$ 与三个二维因子的张量一致。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**练习 19.1 解答。** 共轭将对换的两个标号同时由 $r$ 置换，故 $rsr^{-1}=t$，$rtr^{-1}=(13)$。第一积非零，是 $P_tU_e=P_t$。反向乘时用 $r^{-1}tr=s$，积为 $P_s$。第三式的左箭头从 $r^{-1}sr=(13)$ 出发，右箭头到达 $t$，两标签不匹配，故和式 (19.1) 一致，积为零。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**练习 19.2 解答。** 对 $P_tU_r$，源为 $r^{-1}tr=s$，中心化群系数为 $t_t^{-1}r t_s=r^{-1}r=e$，所以矩阵元素为 $E_{t,s}\otimes e$。对 $P_tU_{rs}$，源为 $s^{-1}r^{-1}tr s=s$，而 $t_t^{-1}(rs)t_s=s$，所以元素为 $E_{t,s}\otimes s$。两个箭头搬同一个源标签到同一个目标标签，但在源纤维中相差中心化群的一个非平凡作用。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**练习 19.3 解答。** 阿贝尔群的每个共轭类只有一点，且每个元素的中心化群是整个 $G$。由 (19.4)，每块是 $1$ 阶矩阵的 $kG$，正好有 $|G|$ 块；也可以由 (19.1) 中只有 $x=y$ 时才非零直接读出。对 $\mathbb C$，有限阶算子可对角化，阿贝尔群的算子彼此交换，故其表示的简单模只是一维特征。于是双上的一维模由标签 $a\in G$ 和复特征 $\chi:G\to\mathbb C^\times$ 确定；$P_x$ 作用为 $\delta_{x,a}$，$U_g$ 作用为 $\chi(g)$。每个一维模至少有一个 $P_x$ 非零，且正交与和为单位使该标签唯一，所以没有遗漏。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**练习 19.4 解答。** $\operatorname{Mat}_n(R)$ 的中心由同一个中心元素置于每个对角位置的标量矩阵组成：与各对角矩阵单位交换迫使非对角项为零，与非对角矩阵单位交换迫使各对角项一致，再与有 $R$ 系数的矩阵交换迫使这个系数在 $Z(R)$ 内。群代数中 $\sum_{a\in H} c_a a$ 与各群元素交换，当且仅当每次共轭都不改变其系数向量，即 $c_a$ 在每个共轭类上常数；按类求和的元素构成一组基。于是三块的中心维数分别为 $3,2,3$，相加得 $8$。所有判据仅使用基的系数相等，不使用除以群阶。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**练习 19.5 解答。** 增广 $\varepsilon:kG\to k$ 把每个群元素送到 $1$，是到平凡模的满射。若有 $kG$-线性截面， $1$ 的像必须在左正则作用下不变。因为左平移在基 $G$ 上传递，不变向量的所有基系数相同，只能是 $c\sum_g g$。但它的增广是 $c|G|=0$，不可能等于 $1$，故没有截面。半单代数上的满射会分裂，所以 $kG$ 不是半单。若 $D_k(G)$ 半单，其单位共轭类直积块也会半单（该块上的模可经投影视为整个代数的模），矛盾。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**练习 20.1 解答。** $v$ 的标签为 $s$，故一般半编织是 $v\otimes w\mapsto sw\otimes v$。若 $w$ 在平凡表示中，得到 $w\otimes v$；若在符号表示中，得到 $-w\otimes v$。在左正则表示上，$\gamma_{kG}(v\otimes e)=s\otimes v$，系数读出 $p_s(v)=v$、$p_e(v)=0$，正还原指定的分次。$V$ 自己虽然是平凡表示，通过另一个表示时仍会按它的标签从对方取作用。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**练习 20.2 解答。** $c_{V,W}$ 中出手的标签是 $r$，在 $W$ 上作用为 $\omega$，故 $v\otimes w\mapsto\omega\,w\otimes v$。$c_{W,V}$ 中标签是 $e$，作用恒等，故 $w\otimes v\mapsto v\otimes w$。连续交换两次得到 $\omega\,v\otimes w$，由于 $\omega\ne1$，这不是恒等。所以即使 $G$ 阿贝尔、两个标签的乘积顺序无关，该编织也不必对称。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**练习 20.3 解答。** 由于 $L$ 支撑在单位标签上，(20.1) 让 $T\otimes L$ 仍支撑在三个对换所成的共轭类。在代表 $s=(12)$ 的一维分量里，$s$ 的共轭作用固定 $e_s$；但在 $L$ 上乘 $-1$，于是对角作用在 $e_s\otimes L$ 上乘 $-1$。这正是 $Z_G(s)\simeq C_2$ 的非平凡特征。$T$ 在这同一个分量上是平凡特征，两者不同，按第十九章分类不能同构。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**练习 20.4 解答。** 对 $(s,t)$ 且 $st=r$，(20.2) 给新对 $(sts^{-1},s)=(rs,s)$，其积仍为 $r$。可用第一个对换 $s$ 唯一标记这三组有序对；左乘 $r$ 对这些标记有三阶且无不动点，所以编织在基上是一个三循环。另外 $srs=r^{-1}$，因为一个对换共轭三循环会反转其方向；故 $r^{-1}sr=r^{-2}s=rs$。对两个分量同时作 $r^{-1}$ 的共轭，保持积 $r$，且给同一个新首项 $rs$，第二项由积唯一决定。因此这个编织在该纤维上确实等于所述中心化群作用。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**练习 20.5 解答。** $x$ 稳定自己的标签，故 $\theta_V$ 保分次，且在 $V_x$ 上逆为作用 $x^{-1}$。与 $g$ 交换是因为 $\theta_V(gv_x)=(gxg^{-1})gv_x=gxv_x$；保持分次的 $G$-线性映射也显然与它交换，故自然。验证等式时，先得到 $xv_x\otimes yw_y$。第一次交换变成 $(xy)w_y\otimes xv_x$，首项标签已经是 $xyx^{-1}$。第二次交换将这个标签作用于 $xv_x$，得到 $(xy)v_x\otimes(xy)w_y$；这正是对张量积齐次标签 $xy$ 的作用。于是两种途径在齐次张量上相同，由线性得结论。

</div>

## 第二十一章

[返回章末习题](21_natural_endomorphisms_and_finite_bialgebra_reconstruction.md#习题)

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** $E_{12}$ 的作用与任意模态射交换，因为模态射按定义保持所有 $A$ 元素的作用，这便是对遗忘函子的自然性。在标准模的基向量 $e_2$ 上，$E_{21}E_{12}e_2=e_2$，却有 $E_{12}E_{21}e_2=0$，故这一分量不保持 $E_{21}$ 的作用。若任意 $a$ 的所有分量都为模态射，特别是左乘 $a$ 在左正则模上与每个左乘 $b$ 交换；作用在 $1$ 上得 $ab=ba$。反之，中心元素的分量处处是模态射。矩阵与 $E_{11}$ 交换便为对角，继而与 $E_{12}$ 交换迫使两个对角元相等，所以这里恰为标量矩阵。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 对两种余乘，$v_1\otimes v_1$ 都送到零，$v_1\otimes v_2$ 和 $v_2\otimes v_1$ 都送到 $v_1\otimes v_1$，因为附加的 $u\otimes u$ 在三者上为零。对 $v_2\otimes v_2$，第一种给 $v_1\otimes v_2+v_2\otimes v_1$，第二种还加 $v_1\otimes v_1$。因此两种像都由 $v_1\otimes v_1$ 及所求最后一个向量张成，这两个向量线性独立，秩都是二。相同秩不意味着在指定底层张量空间上是同一个作用。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 任何余单位是含幺代数同态，故把平方为零的 $u$ 送到域中的零。将 $\Delta(u)$ 在基 $1\otimes1,u\otimes1,1\otimes u,u\otimes u$ 展开，两条余单位等式迫使第一项系数为零、第二和第三项系数为一，只有第四项系数可以变化。无论第四项取什么，平方都是 $2u\otimes u$，因为带该项的其他乘积以及两个线性项各自的平方都含 $u^2$。该平方非零，与 $\Delta(u^2)=0$ 矛盾。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 点函数 $\delta_b$ 作用为 $b$ 次投影。在张量积上，它保留且仅保留满足 $gh=b$ 的分量 $V_g\otimes W_h$。由于两个分量投影张量为 $\delta_g\otimes\delta_h$ 的作用，引理 21.1 确定 $\Delta(\delta_b)=\sum_{gh=b}\delta_g\otimes\delta_h$，其中 $(g,h)$ 是有序对。单位对象放在单位元 $1_G$ 次，所以 $\varepsilon(\delta_b)$ 在 $b=1_G$ 时为一，其他时候为零。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 对任意基元素 $m,n\in M$，有 $\Delta(mn)=mn\otimes mn=\Delta(m)\Delta(n)$，且 $\varepsilon(mn)=1=\varepsilon(m)\varepsilon(n)$，两图也保持单位。每个基元素余乘后再拆分的结果都是 $m\otimes m\otimes m$，两个余单位式各还原 $m$，故双代数公理成立。$e$ 的作用形成自然变换，$\Delta(e)=e\otimes e$ 和 $\varepsilon(e)=1$ 使它与张量及单位相容。但是在一维模 $1$ 作用为恒等而 $e$ 作用为零，这满足 $e^2=e$，在该分量自然变换为零，故不可逆。

</div>

## 第二十二章

[返回章末习题](22_duality_recovers_antipodes_and_tensor_automorphisms.md#习题)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 取 $S(f)(x)=f(x^{-1})$。双代数的乘法是逐点乘法，所以对任一二元函数 $F(g,h)$，$m(S\otimes\operatorname{id})F$ 在 $x$ 处等于 $F(x^{-1},x)$。当 $F=\Delta(f)$ 时得到 $f(x^{-1}x)=f(1_G)=\varepsilon(f)$，与常值函数 $\varepsilon(f)1$ 相同。另一边 $m(\operatorname{id}\otimes S)\Delta(f)$ 在 $x$ 处取 $f(xx^{-1})$，也相同。左右卷积逆条件共同确定反极。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** 例 22.3 给出 $k[C_n]$ 的张量自同构群为 $C_n$。对 $k^{C_n}$，任一特征由生成元像 $z$ 决定，必要且充分条件为 $z\in k^\times$ 且 $z^n=1$，乘法是逐点乘法，对应于根的相乘。若 $\operatorname{char}k=p>0$，写 $n=p^a m$ 且 $p\nmid m$，则 $X^n-1=(X^m-1)^{p^a}$。在代数闭域中，$X^m-1$ 有 $m$ 个不同根，因为导数 $mX^{m-1}$ 在根处非零，所以后一个自同构群有 $m$ 个元素。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 群代数给出 $S_3$，任何特征都是六个元素。函数代数给出 $S_3\to k^\times$ 的群同态；三个对换共轭，在交换群 $k^\times$ 里像必相同，且对换生成 $S_3$，所以一个共同的像确定同态。它平方为一；在特征不为二时共有 $1,-1$ 两种，分别由平凡特征和符号特征实现，得 $C_2$。在特征二时 $(z-1)^2=0$ 只有 $z=1$，故至多一个，平凡特征确实存在。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** 对 $\Delta_0$，反极条件在生成元上给 $S(u)=-u=u$；恒等映射在线性基 $1,u$ 上满足两个反极等式。对 $\Delta_1$，$1+u$ 为类群元且平方为一，所以反极固定 $1+u$，也固定 $u$；同样在基 $1,1+u$ 上直接验证。余单位为一的元素恰为 $1+c u$。比较 $u\otimes u$ 的系数，$\Delta_0$ 的类群元条件要求 $c^2=0$，只有 $c=0$；$\Delta_1$ 的要求为 $c^2=c$，有 $c=0,1$。双代数同构保存类群元，因此二者不可能同构。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 若 $z=\sum_{g\in G}a_g g$ 本原，对 $g\ne1_G$ 比较 $g\otimes g$ 的系数：左边 $\Delta(z)$ 为 $a_g$，右边 $z\otimes1+1\otimes z$ 为零。故只可能余下 $a_{1_G}1_G$，比较 $1_G\otimes1_G$ 得 $a_{1_G}=2a_{1_G}$，于是也为零。函数代数中，本原式逐对求值就是 $f(gh)=f(g)+f(h)$，即加法特征；它自动在单位元取零。$C_p$ 的加法特征由生成元像 $c$ 决定，唯一约束为 $pc=0$。在特征零时只有零特征，维数为零；在特征 $p$ 时每个 $c\in k$ 都给一个特征，线性同构于 $k$，维数为一。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1** $x^2$ 的群次数为 $g_0^2$，它作用于 $x^3$ 乘 $q^{2\cdot3}=q$，所以首次编织给 $q x^3\otimes x^2$。再交换时，$g_0^3$ 作用于 $x^2$ 仍乘 $q^6=q$，结果为 $q^2 x^2\otimes x^3$。因 $q$ 五阶而 $q^2\ne1$，不是原向量；六角式并不要求双重互换等于恒等。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2** 将所有 $V$ 向右搬，$(U+V)^2=U^2+(1+q)UV+V^2$；再乘 $U+V$ 得 $(U+V)^3=U^3+(1+q+q^2)U^2V+(1+q+q^2)UV^2+V^3$。用 $U^aV^b=x^a\otimes x^b$ 即给两条余乘。若 $q=-1$，平方的中间系数消失，第一个是 $x^2$。若 $q$ 三阶，则平方中间系数不为零，立方两个中间项都消失，第一个是 $x^3$。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3** 共轭作用保群乘法，并把 $g$ 的次数送到共轭次数，故可用命题 23.1。基元素乘法为 $(s\otimes t)(a\otimes b)=sta t^{-1}\otimes tb$。按题设送到 $(stat^{-1}tb,tb)=(st ab,tb)$，正是 $(st,t)(ab,b)$；映射在基上的逆为 $(p,t)\mapsto pt^{-1}\otimes t$，故是代数同构。若把基元素原样送入，以 $t=(12),a=(23)$ 为例，$(1\otimes t)(a\otimes1)=(13)\otimes t$，而在普通群代数中 $(e,t)(a,e)=(a,t)$。因此原样读法一般不保乘法。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4** 此时编织二项式系数退化为普通二项式系数在特征 $p$ 的值。对 $1\le j\le p-1$，$\binom pj$ 被 $p$ 整除，故 $\Delta_R(x^p)=x^p\otimes1+1\otimes x^p$，理想 $(x^p)$ 是稳定的余理想，而且反极 $x^p\mapsto(-1)^p x^p$ 保持它。对 $2\le m<p$，$x^{m-1}\otimes x$ 的系数 $m$ 非零，故 $x^m$ 不本原且 $(x^m)$ 不是余理想。任意更高次的齐次理想都包含在 $(x^p)$ 中，所以最大理想就是它；当 $p=2$ 中间候选为空，仍成立。原定理把 $[m]_1=m$ 判作永不为零，正是用了特征零。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5** 反极依次给 $1,-x,qx^2,-q^3x^3$。再次施行同一线性映射，依次得到 $1,x,q^2x^2,q^6x^3$。四阶根满足 $q^2=q^6=-1$，且特征零，所以平方固定前两项，在后二项上取负，不是恒等。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1** $q=-1$，基为 $1,\gamma,\gamma^2,\gamma^3,X,X\gamma,X\gamma^2,X\gamma^3$。由余乘保乘，
$\Delta(X\gamma^2)=X\gamma^2\otimes\gamma^2+\gamma^3\otimes X\gamma^2$。反极公式给 $S(X\gamma^2)=-\gamma^{-2}\gamma^{-1}X=-\gamma X=X\gamma$，最后一步用 $\gamma X=-X\gamma$。这里的 $\gamma^{-3}=\gamma$ 用了四阶关系。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2** 令 $U=X\otimes1$、$V=\gamma\otimes X$，则 $VU=\gamma X\otimes X=qX\gamma\otimes X=qUV$。故
$$
\Delta(X^a\gamma^b)
=\sum_{j=0}^a C_{a,j}(q)\,X^{a-j}\gamma^{b+j}\otimes X^j\gamma^b .
$$
先展开 $(U+V)^a$，其正规顺序为 $U^{a-j}V^j$，再右乘 $\gamma^b\otimes\gamma^b$，所以不会新添交换因子。给出 $q$ 的正是 $VU$ 里的左槽 $\gamma X$，不是右槽内碰到一个 $X$。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3** 对上题展开在右槽施 $\pi$ 时，只有 $j=0$ 留下，结果为 $X^a\gamma^b\otimes g_0^b$，所以右余不变空间由 $X^a$ 张成。在左槽施 $\pi$ 时，只有 $j=a$ 留下，结果为 $g_0^{a+b}\otimes X^a\gamma^b$，故左余不变空间由 $X^a\gamma^{-a}$ 张成。把这两种条件在共同的张量积基上同时比较，要求 $b=0$ 且 $a\equiv0\pmod N$。因为 $0\le a<d\le N$，只剩 $a=0$，交空间为 $k1$。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4** 有 $S(\gamma)=\gamma^{-1}$、$S(X)=-\gamma^{-1}X$。利用普通 Hopf 反极反转乘法，$S^2(X)=-S(X)S(\gamma^{-1})=\gamma^{-1}X\gamma=q^{-1}X$，且 $S^2(\gamma)=\gamma$。所以基向量 $X^a\gamma^b$ 的特征值是 $q^{-a}$；所有特征值的 $d$ 次方都是一，而 $X$ 的特征值恰为 $d$ 阶，故 $S^2$ 的阶正好为 $d$，特别有 $S^{2d}=\mathrm{id}$。若 $N>2$，$S$ 在 $\gamma$ 上是非平凡的取逆，每个能使 $S^k$ 恒等的 $k$ 必为偶数；若 $N=2$，则 $d=2$，$S^2$ 有偶数阶，同样不可能有奇数次的 $S$ 幂恒等。因此 $S$ 的阶为 $2d$。当 $d$ 奇时，只知 $S^2$ 阶为 $d$ 本来有两种可能，$\gamma$ 的取逆排除了 $S$ 阶为 $d$ 的可能。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5** 因群作用平凡，乘法 $(a\#g)(b\#h)=ab\#gh$ 就是普通张量积乘法。然而写 $X=x\#e,\gamma=1\#g_0$，仍有 $\Delta(X)=X\otimes1+\gamma\otimes X$。翻转后差值为 $X\otimes(1-\gamma)-(1-\gamma)\otimes X$，不为零，因为 $X$ 与 $1-\gamma$ 是线性无关向量。两份原来的 Hopf 代数余交换，普通张量积也余交换，而余交换性在 Hopf 同构下保留，故所得 Hopf 代数不与普通张量积同构。

</div>

## 第二十五章　双生成元 Nichols 代数与量子线性空间

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

对 $Axy+Byx$，余乘的两个混合槽系数为 $A+sB$ 与 $rA+B$，行列式为 $1-rs\ne0$，故两者均为零只在 $A=B=0$。若一个商不改变整个一次空间，却杀去一个这样的非零二次元，则该元余乘的 $(1,1)$ 项在商的两个一次槽都保持原样，至少有一个非零；但零元素的余乘为零，矛盾。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

两指数独立，因此总次数 Hilbert 多项式为
$$
(1+t+t^2)(1+t+t^2+t^3)=1+2t+3t^2+3t^3+2t^4+t^5.
$$
先把 $y^2x$ 写成 $r^{-2}xy^2$，再将 $y^2$ 跨过来自第二个因子的 $x$，又乘 $r^{-2}$，得到 $r^{-4}x^2y^3$，其两指数都未越界。另一乘积中 $x$ 指数达到三，正规候选项 $r^{-2}x^3y^3$ 为零。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

把 $x^2$ 的三个余乘项与 $y$ 的两个余乘项相乘，得到
$$
\begin{aligned}
\Delta(x^2y)={}&x^2y\otimes1+1\otimes x^2y+x^2\otimes y+r^2 y\otimes x^2\\
 &+(1+q)x\otimes xy+(1+q)r\,xy\otimes x.
\end{aligned}
$$
例如 $x^2\otimes y$ 对应左槽双次数 $(2,0)$、右槽双次数 $(0,1)$，系数为一，且这两个单项式非零；没有别项能抵消。因此 $x^2y$ 不是本原元。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

若 $N_x\nmid n$，则 $[n]_{q_x}\ne0$，余乘里 $x^{n-1}\otimes x$ 在商中保持非零，故不相容。若 $n=N_x$，已知 $x^{N_x}$ 本原，故其理想是余理想。若 $n=mN_x$ 且 $m>1$，设 $z=x^{N_x}$，它与自己交叉的系数为 $q_x^{N_x^2}=1$，所以 $\Delta z^m$ 是普通二项式展开，混合项 $m z^{m-1}\otimes z$ 在商中仍然非零；此处使用特征零。正规单项式构造（让 $y$ 指数无上界、把 $x$ 截在 $n$ 以下）保证前述混合槽没有额外归零。所以只有 $n=N_x$ 可行。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

对 $x^a y^b$ 试用乘子 $s_a t_b$，其中 $s_a=(-1)^a q_x^{a(a-1)/2}$，$t_b=(-1)^b q_y^{b(b-1)/2}$。无论将候选反极施于左槽还是右槽，两槽最后相乘时，都要把左槽的 $b-j$ 个 $y$ 挪过右槽的 $i$ 个 $x$，故乘 $r^{-i(b-j)}$，正好抵消（25.3）的交叉系数。施于右槽时，留下两个独立的二项式和
$$
\left(\sum_i C_{a,i}(q_x)s_i\right)
\left(\sum_j C_{b,j}(q_y)t_j\right).
$$
按第二十三章的有限乘积公式，任一正指数使对应乘积含 $1-q^0=0$；两个指数为零时该值为一。施于左槽时，利用 $C_{a,i}=C_{a,a-i}$、$C_{b,j}=C_{b,b-j}$ 得同样结果。故两边都是所需的卷积单位，反极正为 $S_R(x^a y^b)=s_a t_b x^a y^b$。

</div>

## 第二十六章　一个十六维提升：改了哪条关系还保留余乘

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

按普通张量乘法，
$$
\begin{aligned}
\Delta(XY)&=XY\otimes1+Xh\otimes Y+gY\otimes X+z\otimes XY,\\
\Delta(YX)&=YX\otimes1+Yg\otimes X+hX\otimes Y+z\otimes YX.
\end{aligned}
$$
相加消掉两组混合项。又 $\Delta(e_\pm)=(1\otimes1\pm z\otimes z)/2$，用 $1=e_++e_-,z=e_+-e_-$ 代入得
$$
\Delta(e_+)=e_+\otimes e_++e_-\otimes e_-,
\qquad
\Delta(e_-)=e_+\otimes e_-+e_-\otimes e_+.
$$
二者均不只落在自身块的张量平方，块作为子空间在余乘下并不封闭，所以不是这样的 Hopf 子代数分解。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

该块中 $XY+YX=\mu\,1$，故 $P+Q=1$。平方零关系给 $XY\,YX=0=YX\,XY$，从而 $PQ=QP=0$，再乘 $P+Q=1$ 得 $P^2=P,Q^2=Q$。还有 $XYX=(\mu-YX)X=\mu X$、$YXY=\mu Y$，故
$$
PX=XQ=X,\quad QX=XP=0,\qquad QY=YP=Y,\quad PY=YQ=0.
$$
因此 $X$ 从 $Q$ 角移到 $P$ 角，$Y$ 从 $P$ 角移到 $Q$ 角。这两种箭头在矩阵实现中就是两个非对角矩阵单位的倍数。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

令 $X=E_{12},Y=2\lambda E_{21}$，并令 $D=\operatorname{diag}(1,-1)$。两种表示分别取 $g=D,h=-D$ 与 $g=-D,h=D$；它们都使 $z=-I$，故 $XY+YX=2\lambda I$，平方零、翻符号等关系也成立。$X,Y$ 生成整个矩阵代数，所以两种作用都简单。任一等价的交织算子须同时与 $X,Y$ 交换，所以是一个标量；非零标量不能把 $D$ 交织到 $-D$。因此两者不等价。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

总变量次数零、一、二时，$(a,b)$ 的选择数依次为一、二、一，每种都配四个群元，故三层为 $4,8,4$。若群状元 $U$ 的最小过滤层次数 $d>0$，则 $\Delta U$ 的张量总次数至多 $d$，但 $U\otimes U$ 在双槽 $(d,d)$ 的关联分次中有非零顶项 $\overline U\otimes\overline U$，总次数 $2d>d$。这与 $\Delta U=U\otimes U$ 矛盾。因此它在零次层 $k[G]$。写作 $\sum_{s\in G}c_s s$ 并比较两个槽的不同群标签，得 $c_sc_t=0$ 对所有 $s\ne t$ 成立；余单位为一又迫使唯一非零系数为一，得到所列四个元。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

$\lambda=0$ 时有玻色化投影，或者直接令 $X,Y$ 映到零、群元保持原样，按（26.1）和（26.2）核对即为 Hopf 收缩。反过来，任一收缩 $\pi$ 甚至作为代数映射，就要满足 $g\pi(X)=-\pi(X)g$ 和 $g\pi(Y)=-\pi(Y)g$。目标 $k[G]$ 交换，而 $2g$ 可逆，故两个生成元都映到零。于是混合关系给 $\lambda(1-z)=0$ 于 $k[G]$；$1,z$ 是不同基元，故 $\lambda=0$。这说明非零提升不能保留玻色化原有的收缩。

</div>

## 第二十七章　根树切割与反极

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

链上的每个下闭集必是从根开始的一个前缀，长度可为零到四，所以 $\Delta l_4=l_4\otimes1+l_3\otimes l_1+l_2\otimes l_2+l_1\otimes l_3+1\otimes l_4$。三重余乘等价于任选两个嵌套前缀，长度 $0\le i\le j\le4$；三层依次长 $4-j,j-i,i$。这恰对应三项非负整数和为四，数量 $\binom62=15$。也可从两结合次序分别通过 $1+2+3+4+5=15$ 计数。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

链的前缀长度取零到三，故 $\Delta l_3=l_3\otimes1+p\otimes q+q\otimes p+1\otimes l_3$。两叶树多出保留哪一个叶的选择，故 $\Delta f=f\otimes1+2p\otimes q+p^2\otimes p+1\otimes f$。由 (27.4) 且 $S(p)=-p,S(q)=-q+p^2$，得 $S(l_3)=-l_3+2pq-p^3$。对两叶树得到 $S(f)=-f-2S(p)q-S(p^2)p=-f+2pq-p^3$。虽然中间项不同，反极对二点链的第二修正 $p^2$ 与对两单点森林的乘法性恰使两次最终修正相同。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

取余乘各张量项并逐个求值，得到 $(\phi*\psi)(p)=a+x$、$(\phi*\psi)(q)=b+y+ax$、$(\phi*\psi)(f)=c+z+2ay+a^2x$。其中平方项来自 $\phi(p^2)=a^2$。取 $\phi$ 对前面反极公式求值，得逆的三个值为 $-a,-b+a^2,-c+2ab-a^3$，代入相应卷积式均为零，正好是非空树上余单位的值。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

链的下闭集总是某个前缀，故 $\Delta l_n=\sum_{i=0}^n l_{n-i}\otimes l_i$。反极左逆等式给次数 $n>0$ 时 $\sum S(l_{n-i})l_i=0$，常数项为一，所以 $S(L)L=1$，即所求逆。展开 $L^{-1}=1-(L-1)+(L-1)^2-(L-1)^3+(L-1)^4-\cdots$，取 $t^4$ 的系数，分别给 $-l_4$、$2p l_3+q^2$、$-3p^2q$、$p^4$。故 $S(l_4)=-l_4+2pl_3+q^2-3p^2q+p^4$。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

下闭集或者为空，或者保留根并任选 $i$ 个叶，其中后者的剪下森林为 $p^{m-i}$，保留树为 $C_i$，共有 $\binom mi$ 种。因此 $\Delta C_m=C_m\otimes1+\sum_{i=0}^m\binom mi p^{m-i}\otimes C_i$，其中 $i=m$ 项为 $1\otimes C_m$。用反极左逆式并把 $C_m\otimes1$ 的项移到一侧，得
$$
 S(C_m)=-\sum_{i=0}^m \binom mi (-p)^{m-i}C_i ,
$$
这里 $S(p^{m-i})=(-p)^{m-i}$ 由乘法性。$m=2$ 时正好恢复 $-f+2pq-p^3$。

</div>

## 第二十八章　对偶本原元、自同构重数与包络

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

次数三的森林为 $l_3,f,pq,p^3$。三点链的两种单边剪法分别给 $p\otimes q$、$q\otimes p$，每种一次；两叶树只给 $p\otimes q$ 型的单边剪法，两次。森林 $pq$ 可将一个完整分量置左、另一个置右，故两指定张量各出现一次；若对其二点链内部剪，两个张量总有一侧非指定树型。森林 $p^3$ 无二点树型不能给所要项。因此
$$
 \delta_p*\delta_q=\delta_{l_3}+2\delta_f+\delta_{pq},\qquad
 \delta_q*\delta_p=\delta_{l_3}+\delta_{pq}.
$$
交换子是 $2\delta_f$，也确实不再在任何多树森林上取非零值。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

$a_p=1,a_f=2$。接到 $f$ 的根时产生三叶星树 $U$，只有一个嫁接位置，三个叶可以任意置换故 $a_U=6$；在 $U$ 剪任一叶都给 $p,f$，所以剪法三种。式 (28.2) 是 $6\cdot1=1\cdot2\cdot3$。若接到原有两个叶之一，产生同一种不对称四点树 $V$，故嫁接位置二个，自同构阶 $a_V=1$（两个根孩子不等型，分别不能再换）。只有剪掉二点链孩子的末叶，才能恢复剪下单点和含根两叶树；剪另一根孩子只留下三点链。因此此时 $c_{p,f}^V=1$，式为 $1\cdot2=1\cdot2\cdot1$。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

在 $q$ 中只有一条边，故 $\Delta q$ 的 $p\otimes p$ 系数一。在 $p^2$ 中挑一个分量保留有两种选择，故系数二。次数二只有这两种森林，得到 $\delta_p*\delta_p=\delta_q+2\delta_{p^2}$。在特征二时第二项消失，故平方等于 $\delta_q$，仍是本原。命题 28.1 说本原元空间由单棵树对偶张成，并没有说所有本原元的乘积都不可能本原。这里恰因特征二的交叉项系数二消失，使本原元平方仍本原。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

生成元的次数分别是 $1,2,3,3$，所以次数三的有序词恰为 $\delta_p^{*3}$、$\delta_p*\delta_q$、$\delta_{l_3}$、$\delta_f$。按森林分量数，第一词在三单点森林上的值为 $3!=6$，第二词在 $pq$ 上的值一且在三单点上为零；后两词只在各自的单树上取一，在其他森林上为零。因而评价矩阵按分量数给三角结构，对角为六、一、一、一，在特征零可逆。所以这四词恰为基，维数四。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

设本原生成子代数中某元素的次数三分量要在 $p^3$ 上取非零值。对任何由齐次本原元相乘且总次数为三的词，若不足三个因子，就无法为三个原连通分量安排各自非空的层，故取值零；若恰三个因子，则各次数一，均为 $\delta_p$ 的倍数，评价带有因子 $3!=0$。因此所有这些词的线性组合在 $p^3$ 上也为零，而 $\delta_{p^3}$ 在其上取一，矛盾。一般非齐次本原元仍可按次数拆分成齐次本原元，因为余乘与分次相容，且其常数项为零。对它们的任意词展开，并取次数三时，仍只是上述齐次词的和，所以放宽生成元齐次性不改变障碍。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

设 $U=(a+b,c)+(a,b+c)$，$V=(a+b+c)$，$w=(a,b,c)$。由连续块权分别得 $\mathcal E w=w+U/2+V/6$、$\mathcal L w=w-U/2+V/3$，又 $\mathcal L U=U-V$，$\mathcal L V=V$。于是 $\mathcal L\mathcal E w=w-U/2+V/3+(U-V)/2+V/6=w$。即使出现相同字，也保留上述线性和的重数，所以计算不受影响。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

先作 $\eta$ 再作 $\theta$，普通形式复合为
$$
 \theta(\eta(t))=t+(b+c)t^2+2bc\,t^3+cb^2t^4.
$$
在长三的字上最多只需前三个系数。连续块长 $(1,1,1)$ 权一，$(1,2),(2,1)$ 各权 $b+c$，$(3)$ 权 $2bc$。因此结果是 $(a_1,a_2,a_3)+(b+c)((a_1+a_2,a_3)+(a_1,a_2+a_3))+2bc(a_1+a_2+a_3)$。两阶段直接切法中，三字合一块只能先分为一块长二与一块长一，再合并，恰两种切口，权均 $bc$。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

普通交错为 $(2,1,3)+(1,2,3)+(1,3,2)$。作 $\mathcal E$ 得三项原长字以及
$$
 (3,3)+\tfrac12(2,4)+\tfrac12(4,2)
 +(1,5)+\tfrac12(6).
$$
另一侧 $\mathcal E u=(2)$、$\mathcal E v=(1,3)+(4)/2$。先求 $(2)*(1,3)$，得三项原长字、$(3,3)$ 与 $(1,5)$；另 $(2)*(4)/2$ 给 $(2,4)/2+(4,2)/2+(6)/2$。两边逐项相同。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

$n$ 个单字母的标记位置可任意排列，所有排列忘掉标签后皆为 $w_n$，所以普通洗牌幂为 $n!w_n$。其指数变换是
$$
 \sum_{r_1+\cdots+r_s=n,\ r_i>0}
 \frac{n!}{r_1!\cdots r_s!}(r_1a,\ldots,r_sa).
$$
系数是多项式系数；不同连续块长给不同的正整数部件列（因为 $a>0$）。由定理 29.2，这又正是 $a$ 的 $n$ 次合并洗牌幂。取 $n=3$ 得 $6(a,a,a)+3(2a,a)+3(a,2a)+(3a)$。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

先作 $\mathcal L(a,b)=(a,b)-(a+b)/2$。普通反极在双字母项带正号反序，在单字母项带负号，结果 $(b,a)+(a+b)/2$。最后作 $\mathcal E$ 得 $(b,a)+(a+b)$。因 $\Delta(a,b)=1\otimes(a,b)+(a)\otimes(b)+(a,b)\otimes1$，左反极卷积结果是 $(a,b)-(a)*(b)+(b,a)+(a+b)=0$，恰为该非空字的余单位值。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

按合成长度收集，长度一为 $(4)$；长度二为 $(1,3),(2,2),(3,1)$；长度三为 $(1,1,2),(1,2,1),(2,1,1)$；长度四为 $(1,1,1,1)$。故
$$
 \begin{aligned}
 P_4&=\mathbf H_4-\tfrac12(\mathbf H_1\mathbf H_3+
               \mathbf H_2^2+\mathbf H_3\mathbf H_1)\\
 &\quad+\tfrac13(\mathbf H_1^2\mathbf H_2+
             \mathbf H_1\mathbf H_2\mathbf H_1+\mathbf H_2\mathbf H_1^2)
             -\tfrac14\mathbf H_1^4.
 \end{aligned}
$$
不能把三项不同次序的长度三字合并成同一个普通交换单项式。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

三向量均本原，因为首个由定理 30.1 给出，后两者由本原空间对交换子封闭给出。其自由结合 $P$ 字展开分别为 $P_4$、$P_1P_3-P_3P_1$、$P_1^2P_2-2P_1P_2P_1+P_2P_1^2$，恰分别是长度一、二、三的非零组合；因此它们线性无关。式 (30.5) 给 $g_4=((16-1)-(4-1))/4=3$，故三者就是基。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

七的除数只有一与七，故 $g_7=((128-1)-(2-1))/7=18$。八的除数中仅一和二有非零 Möbius 值，所以 $g_8=((256-1)-(16-1))/8=30$。对于连通正分次的多项式代数 $R$，正次部分 $R_+$ 模其乘积理想 $R_+^2$ 的权重 $n$ 正由那个权重的独立变量类组成，因为所有至少含两个变量的单项式恰落在乘积理想中。应用定理 30.2，这维数为 $g_n$；而权重 $n$ 的全部维数 $2^{n-1}$ 同时包含低权重变量的乘积，不能当作新生成元的数目。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

权重一只有 $M_{(1)}$。权重二的低次乘积为 $M_{(1)}^2=2M_{(1,1)}+M_{(2)}$，所以 $M_{(2)}$ 的类不为零，恰补一维。权重三的低次乘积空间由
$$
 \begin{aligned}
 M_{(1)}^3&=6M_{(1,1,1)}+3M_{(1,2)}+3M_{(2,1)}+M_{(3)},\\
 M_{(1)}M_{(2)}&=M_{(1,2)}+M_{(2,1)}+M_{(3)}
 \end{aligned}
$$
张成。若 $cM_{(3)}+dM_{(1,2)}$ 属于其张成，先比较 $M_{(1,1,1)}$ 系数迫使第一个乘积的系数为零，再比较 $M_{(2,1)}$ 迫使第二个系数也为零，故 $c=d=0$。因此恰补两维。由定理 30.2 已有某套分次多项式坐标，这四个元素在各自权重的不可分解空间中给可逆线性变换（模低次多项式）。逐权重解出旧变量，保留高于三次的旧变量，即成三角自同构。所以可扩充为全套生成元。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

普通洗牌的权重六结果是 $6(2,2,2)=0$。合并洗牌中先算 $(2)*(2)=2(2,2)+(4)$；再乘 $(2)$ 并按两来源合并的规则展开，得到 $6(2,2,2)+3(2,4)+3(4,2)+(6)=(6)$，非零。这个计算也符合拟对称函数的 Frobenius 公式 $M_{(2)}^3=M_{(6)}$。普通洗牌的该字母是非零幂零元，合并洗牌中对应字母则不是。

</div>

## 第三十一章　置换的移位洗牌、切口与自对偶

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

$\mathbf F_{21}\mathbf F_1$ 将 $3$ 放进 $21$ 的三个空隙，得到 $321,231,213$ 的基元之和。$\mathbf F_1\mathbf F_{21}$ 则要将 $1$ 放进 $32$，得到 $132,312,321$ 的基元之和，因此不交换。$231$ 的两个内部切口分别给 $(1,21),(12,1)$，这里 $1$ 表示一字置换，完整余乘为
$$
\Delta\mathbf F_{231}=1\otimes\mathbf F_{231}
+\mathbf F_1\otimes\mathbf F_{21}
+\mathbf F_{12}\otimes\mathbf F_1
+\mathbf F_{231}\otimes1.
$$
交换张量分量后，两项内部切口变成 $\mathbf F_{21}\otimes\mathbf F_1$ 和 $\mathbf F_1\otimes\mathbf F_{12}$，与原式不同。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

三次洗牌相当于交错来自三个不同来源的单字母 $1,2,3$，没有任何内部次序限制，故六个置换恰各出现一次。二次时 $\mathbf F_1^2=\mathbf F_{12}+\mathbf F_{21}$，两个二字词的内部切口都给 $\mathbf F_1\otimes\mathbf F_1$，所以
$$
\Delta(\mathbf F_1^2)=1\otimes\mathbf F_1^2+2\mathbf F_1\otimes\mathbf F_1+\mathbf F_1^2\otimes1.
$$
特征二时只中间项消失，因子各自没有变成零。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

一般的二次元为 $a\mathbf F_{12}+b\mathbf F_{21}$。减去两端项 $1\otimes v+v\otimes1$ 后，余下 $(a+b)\mathbf F_1\otimes\mathbf F_1$，故恰当 $b=-a$ 时本原。所有解为 $\mathbf F_{12}-\mathbf F_{21}$ 张成的一维空间。特征二时生成元写成 $\mathbf F_{12}+\mathbf F_{21}$，仍非零，因为它是两个不同基元的和。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

$312^{-1}=231$，而 $\mathbf F_{21}\mathbf F_1$ 含 $\mathbf F_{231}$ 恰一次，所以配对值为一。对 $\Delta\mathbf F_{312}$，次数 $(2,1)$ 的唯一切口是 $31|2$，标准化后为 $21|1$；逆配对在这两个小置换上也都给一。若改用同名配对，乘积中没有 $\mathbf F_{312}$，故左边变零；上述切口的两个小置换仍与 $u,v$ 同名，所以右边仍一。这表明配对的取逆不能删。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

先乘得词 $123,132,312$。首字标准化均为 $1$，后二字标准化依次为 $12,21,12$，所以所求部分为 $2\mathbf F_1\otimes\mathbf F_{12}+\mathbf F_1\otimes\mathbf F_{21}$。从原词来看，两个切口的前缀长可为 $(1,0)$ 或 $(0,1)$：前者右边要洗牌两个单字，给 $12,21$；后者左边是第二词的单字，右边只余完整 $12$。因此 $12$ 在右边出现两次，并不是同一个交错被重复计算。

</div>

## 第三十二章　忘掉置换只留下降集，得到怎样的商与对偶

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

$21$ 的下降集为 $\{1\}$，单字没有下降。乘法的三个词为 $213,231,321$，它们的下降集依次是 $\{1\},\{2\},\{1,2\}$。下降映射保乘法，故
$$
L_{\{1\}}^{(2)}L_{\varnothing}^{(1)}
=L_{\{1\}}^{(3)}+L_{\{2\}}^{(3)}+L_{\{1,2\}}^{(3)}.
$$

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

分在第一、二个位置之间时，右边两个位置保留原来的下降，换成局部位置一；分在第二、三个位置之间时，严格比较跨了两套字母表而自动满足，两段内部都没有下降。因此
$$
\Delta L_{\{2\}}^{(3)}=
1\otimes L_{\{2\}}^{(3)}+
L_{\varnothing}^{(1)}\otimes L_{\{1\}}^{(2)}+
L_{\varnothing}^{(2)}\otimes L_{\varnothing}^{(1)}+
L_{\{2\}}^{(3)}\otimes1 .
$$
对 $231$，两个标准化内部切口为 $1|21$、$12|1$，取各自下降集就得到上式。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

不在 $D$ 中的相邻位置是 $3,5$，故分成长度 $3,2,1$ 的三段。前段用 $1,2,3$ 倒排成 $321$，次段用 $4,5$ 倒排成 $54$，最后放 $6$，所得 $321546$ 在一、二、四处下降，在三、五处上升。对于 $L_{\{1\}}^{(3)}$，切口集合可为 $\{1\}$ 或 $\{1,2\}$，对应合成为 $(1,2)$、$(1,1,1)$，所以展开为 $M_{(1,2)}+M_{(1,1,1)}$。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

三字词同类的非单点类是下降集 $\{1\}$ 的 $213,312$ 和下降集 $\{2\}$ 的 $132,231$。所以两条基差取 $\mathbf F_{213}-\mathbf F_{312}$ 与 $\mathbf F_{132}-\mathbf F_{231}$，支撑不交故独立。下降映射满射到四维（四种下降集），原空间六维，故核维数恰二。第一条基差的两个词内部切口都为 $1|12$、$21|1$，相减后只剩两端项，因而本原。第二条的两个词内部切口都为 $1|21$、$12|1$，也本原。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

$D_\alpha=\{2\}$。下降集包含在 $\{2\}$ 的词恰为 $123,132,231$，其中后两者的下降集恰等于 $\{2\}$。它们取逆后分别为 $123,132,312$。由此
$$
\iota(\mathbf H_{(2,1)})=\mathbf F_{123}+\mathbf F_{132}+\mathbf F_{312},
\qquad
\iota(\mathbf R_{(2,1)})=\mathbf F_{132}+\mathbf F_{312}.
$$
尤其 $312$ 的下降集是 $\{1\}$，它会被纳入正是因为逆置换 $231$ 的下降集才是 $\{2\}$，不是因为它自己满足同一条件。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

迭代余乘下，每一份 $x$ 可以独立被送进某个输出，占有次数 $a_i$ 的一种分配给 $c^{a_i}$。对于 $x^3$ 和合成 $\alpha=(a_1,\ldots,a_r)$，共有整数 $3!/(a_1!\cdots a_r!)$ 种这样的分配，故
$$
\Psi_\zeta(x^3)
=c^3\bigl(M_{(3)}+3M_{(1,2)}+3M_{(2,1)}+6M_{(1,1,1)}\bigr).
$$
又 $\Psi_\zeta(x)=cM_{(1)}$。直接立方时，三个位置全同给 $M_{(3)}$；两个位置相同时，按重复的是较小或较大的变量分别给两个两部件项，各有三种排列；三个位置各不同给六种排列。整数系数在任意特征中都照常解释。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

第十章给 $\Delta\mathbf H_n=\sum_{i+j=n}\mathbf H_i\otimes\mathbf H_j$，所以迭代后每组非负次数且总和为 $n$ 的张量项系数为一。在任意合成 $\alpha$ 上，各正次生成元的特征仍为一，故 $\Psi_\zeta(\mathbf H_n)=\sum_{|\alpha|=n}M_\alpha$。这正是所有非降下标单项式的完全齐次函数 $h_n$，因为按变量出现的重数分组，就恰得每种有序指数列一份。$h_n$ 生成对称函数代数，故像是整个对称函数子代数；在自由代数上压掉 $\mathbf H_i\mathbf H_j-\mathbf H_j\mathbf H_i$ 之后，按下标非增排序的不同字给出 $h_\lambda$ 基，因此这些交换子生成全部核。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

$\Psi_\xi\circ f$ 是分次 Hopf 映射，而且 $\zeta_Q\circ\Psi_\xi\circ f=\xi\circ f$，故按唯一性即为 $\Psi_{\xi\circ f}$。也可逐合成读取，因为 $f$ 保分次与迭代余乘，各次 $\xi_d$ 复合在 $f$ 上恰为输入特征的对应 $d$ 次读数。若 $\zeta=\epsilon_H$，所有正次数读数均为零；任何非空合成都因此得零，只有零次留下，故映射为 $h\mapsto\epsilon_H(h)1$。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

在链上，每个秩恰有一个元素，所以给定合成 $\alpha$ 的真前缀和，就唯一确定所有中间切点。故 $C_n$ 的拟对称函数是 $\sum_{|\alpha|=n}M_\alpha=h_n$。用 $m$ 个变量全置为一，所数的是这些变量总次数为 $n$ 的所有单项式，即 $m$ 个非负整数和为 $n$ 的数目（或从 $m$ 个标签中有重复地非降取 $n$ 个），为 $\binom{m+n-1}{n}$，等于弱链计数。数值在一般域中读作这个整数的像。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

$\zeta'$ 在一部件合成上取 $2$、在恰两部件上取 $1$，更长则取 $0$。第十章余乘按整个部件切开，故 $M_{(a)}$ 仅给合成 $(a)$ 自身一项，系数 $2$。$M_{(a,b)}$ 的单部件读数为 $\zeta'(M_{(a,b)})=1$，给 $M_{(a+b)}$；若分两块，只有按 $a,b$ 的切口，取两份各为二的读数，给 $4M_{(a,b)}$。不能交换两个输出的位置。于是
$$
\Psi_{\zeta'}(M_{(a)})=2M_{(a)},\qquad
\Psi_{\zeta'}(M_{(a,b)})=M_{(a+b)}+4M_{(a,b)}.
$$
特征二中前者为零，后者只剩 $M_{(a+b)}$。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

保持不交换的次序，直接从 $\mathbf H(-t)\mathbf H(t)$ 得
$$
\begin{aligned}
E_2&=2\mathbf H_2-\mathbf H_1^2,\\
E_3&=\mathbf H_2\mathbf H_1-\mathbf H_1\mathbf H_2,\\
E_4&=2\mathbf H_4-\mathbf H_1\mathbf H_3+\mathbf H_2^2-\mathbf H_3\mathbf H_1.
\end{aligned}
$$
第一关系给商中 $\mathbf H_2=\mathbf H_1^2/2$，与 $\mathbf H_1$ 自动交换，故 $E_3$ 不增添限制。最后由 $E_4=0$ 得
$$
\mathbf H_4=\frac{\mathbf H_1\mathbf H_3+\mathbf H_3\mathbf H_1}{2}
-\frac{\mathbf H_1^4}{8}.
$$
两个三次与一次生成元的乘积都应保留，不能合在一个字里。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

$E_1=0$，故一次基是 $M_{(1)}$。二次只有关系 $E_2=2\mathbf H_2-\mathbf H_1^2$，因此二次分量的系数满足 $c_{11}=2c_2$，基为 $M_{(2)}+2M_{(1,1)}$。三次的理想由 $\mathbf H_1E_2$、$E_2\mathbf H_1$ 与 $E_3$ 张成；$E_3=(E_2\mathbf H_1-\mathbf H_1E_2)/2$，已在前两者的张成中。配对前两者给 $c_{111}=2c_{12}=2c_{21}$，而 $c_3$ 自由，故一组基为 $M_{(3)}$ 与 $M_{(1,2)}+M_{(2,1)}+2M_{(1,1,1)}$。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

在次数三，$\eta$ 由 $E_3=\mathbf H_2\mathbf H_1-\mathbf H_1\mathbf H_2$ 读取，两项分别配到 $1,1$，所以 $\eta(h)=0=\epsilon_H(h)$。但 $\mathbf H_1E_2=2\mathbf H_1\mathbf H_2-\mathbf H_1^3$ 在 $h$ 上读出 $2$，因特征不为二而不为零。它是理想元素，所以 $h$ 没有满足两侧也允许切段的检验。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

每个偏序的唯一整段都给 $M_{(2)}$。$B_2$ 有两个中间切点，$C_2$ 只有一个，所以函数分别为 $M_{(2)}+2M_{(1,1)}$ 和 $M_{(2)}+M_{(1,1)}$。前者与 $E_2$ 的配对是 $2-2=0$，后者为 $2-1=1$，故恰有前者在奇子代数内。普通 Möbius 反演在每条秩一子区间给 $-1$，端点值为 $-(1-\text{中间点数})$，故两端点值分别为 $1$ 和 $0$。Euler 性在秩二要求 $+1$，与上述两种不同的行为一致。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

本原性给 $S(x)=-x$，所以 $\zeta^{-1}(x)=\zeta(-x)=-c=\bar\zeta(x)$。两者都是保幺代数同态，而 $x$ 生成整个多项式代数，故处处相等。若 $c\ne0$，$\zeta(x^2)=c^2\ne0$，说明“偶次全取零”不是奇性的意思。普适映射将 $x$ 送到 $cM_{(1)}$，由保乘法可知像是由这一个元素生成的子代数。$c=0$ 时只剩常数；$c\ne0$ 时像为 $k[M_{(1)}]$。其各幂非零且线性独立，因为按次数互异、在 $M_{(j)}$ 上的系数为一（把全部 $j$ 个因子取成同一个变量）。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

$314265$ 的唯一真切口是在第四位之后：前四字母恰为 $1,2,3,4$，第五字母是 $6$ 而非 $5$，更早也没有合适前缀。故 $314265=3142\oplus21$。$213546$ 的真切口是位置 $2,3,5$，故 $213546=21\oplus1\oplus21\oplus1$。$3412$ 不论取前三种非空真前缀都包含太大的标签，不能切，故它本身是一整块。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

两块为 $21$ 与 $43$，选前者在四个位置中的一对，便列出 $2143,2413,2431,4213,4231,4321$ 六项，每项一次。后五项的第一位不为一，前两位不恰为 $\{1,2\}$，前三位又全含 $4$，所以都没有真切口。移项就是
$$
\mathbf F_{2143}
=\mathbf F_{21}\mathbf F_{21}
-\mathbf F_{2413}-\mathbf F_{2431}-\mathbf F_{4213}-\mathbf F_{4231}-\mathbf F_{4321}.
$$
这里后一式的每个被减基元已经是连通生成元。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

由 $c_n=n!-\sum_{j<n}c_j(n-j)!$ 逐次得 $1,1,3,13,71$，例如 $c_4=24-(6+2+3)=13$、$c_5=120-(24+6+6+13)=71$。四阶时，按第一块大小计数为 $c_1 3!=6,\ c_2 2!=2,\ c_3 1!=3,\ c_4 0!=13$，恰合计二十四。这种分类固定的是第一份真实连通块，而不是任取一个可能的切口。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

$u\oplus v$ 的不可分块串就是先列 $u$ 的块，再列 $v$ 的块：两段之间必是切口，而每段内部哪些切口合法不会被另一段的值域平移改变。于是按照 $B$ 的定义，乘法恰把这两个块串接起来。$132=1\oplus21$，而 $21$ 自身不可分，所以
$$
B_{132}B_{21}=\mathbf F_1\mathbf F_{21}\mathbf F_{21}=B_{13254}.
$$
对应的直和词由 $1$、$32$、$54$ 依次用连续值域组成，不能与整个洗牌和混为一谈。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

逆序一份 $u$ 与 $v[a]$ 的洗牌词，会分别保留逆序后的 $u$、逆序后的 $v[a]$ 各自的内部顺序；低值域与高值域仍不变。这给到 $\operatorname{rev}(u)$ 和 $\operatorname{rev}(v)[a]$ 洗牌词间的双射，所以该映射保乘法；逆序两次为恒等，故是自同构。逆序后如果前 $j$ 项是最大 $j$ 个标签，则逆序前的后 $j$ 项正是最大 $j$ 个标签，故前 $n-j$ 项恰为最小的 $n-j$ 项，给真直和切口。反过来也成立。于是自同构恰将直和不可分排列的自由基元送到没有最大值域真前缀的排列基元，这些也自由生成。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

二次两个排列都自逆。要求与 $B_{21}$ 配对分别为零、一，再要求与 $B_{12}$ 配对分别为一、零，得到 $C_{12}=\mathbf F_{12}$，$C_{21}=\mathbf F_{21}-\mathbf F_{12}$。$12$ 有唯一内部边界 $1|1$，故其余乘非端点项为 $C_1\otimes C_1$；$21$ 为一块，余乘没有非端点项。直接代入原 $\mathbf F$ 基的切口公式，两份 $\mathbf F_1\otimes\mathbf F_1$ 在差里抵消。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

$13254=1\oplus21\oplus21$，只可从块边界位置 $1$ 和 $3$ 作内部切口。相应的后、前两块分别是 $21\oplus21=2143$ 与 $1\oplus21=132$，故
$$
\bar\Delta C_{13254}=C_1\otimes C_{2143}+C_{132}\otimes C_{21}.
$$
逆置换已经用在定出每个 $C_w$ 的坐标上；进入对偶基后，余乘的系数由 $B_uB_v=B_{u\oplus v}$ 直接读取，只需找出 $u\oplus v=w$，无须再取逆。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

由 $C_1=\mathbf F_1$、$C_{21}=\mathbf F_{21}-\mathbf F_{12}$，四个积用移位洗牌分别为
$$
\begin{aligned}
\mathbf F_1\mathbf F_{21}&=\mathbf F_{132}+\mathbf F_{312}+\mathbf F_{321},\\
\mathbf F_1\mathbf F_{12}&=\mathbf F_{123}+\mathbf F_{213}+\mathbf F_{231},\\
\mathbf F_{21}\mathbf F_1&=\mathbf F_{213}+\mathbf F_{231}+\mathbf F_{321},\\
\mathbf F_{12}\mathbf F_1&=\mathbf F_{123}+\mathbf F_{132}+\mathbf F_{312}.
\end{aligned}
$$
取对应的第一项减第二项再减第三项加第四项，得 $2(\mathbf F_{132}+\mathbf F_{312}-\mathbf F_{213}-\mathbf F_{231})=2(C_{231}-C_{312})$。在特征二时整个交换子为零，两个三次本原基元本身仍是不同基元。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

$\mathbf F_1$ 本原，且 $\mathbf F_1\otimes1$ 与 $1\otimes\mathbf F_1$ 交换，所以在特征 $p$ 有
$$
\Delta(\mathbf F_1^p)
=(\mathbf F_1\otimes1+1\otimes\mathbf F_1)^p
=\mathbf F_1^p\otimes1+1\otimes\mathbf F_1^p .
$$
$p$ 份单字母因子依次用不同的连续值域，全部 $p!$ 个排列各是一次洗牌，故 $\mathbf F_1^p=\sum_{w\in S_p}\mathbf F_w\ne0$，不受 $p!$ 在域中取零的影响。$p\ge2$ 时它当然是正次乘积。推论 36.2 说本原元在 $C_w$ 坐标上由单块张成，而正次乘积在 $B_w$ 坐标上由多块张成；这是两张不同的基，不断言这两个子空间没有公共向量。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

迭代余乘的所有正次输出，按 $n$ 的有序正部件分配，各项系数一。由于 $p$ 只保留大小一和二，$n=1$ 得 $\Phi(d_1)=u$；$n=2$ 有分配 $2$ 与 $1+1$，给 $\Phi(d_2)=v+u\otimes u$。$n=3$ 的可用分配为 $1+2,2+1,1+1+1$，故
$$
\Phi(d_3)=u\otimes v+v\otimes u+u\otimes u\otimes u .
$$
这些是不同长度的张量，不能把 $u\otimes v$ 与 $v\otimes u$ 并成一个无序项。

</div>


## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

根为二，左孩子一；右孩子四，四的左、右孩子分别是三、五。非平凡子树大小是根的五和右子树的三，故类大小为 $5!/(5\cdot3)=8$。裁到 $[3,5]$，跳过根二，结果原标签根四、左三右五；标准化成根二、左一右三。裁到 $[1,3]$，保留根二与左一，右侧要跳过四再保留三，得到根二、左一右三。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

$213$ 与 $231$ 都给根二、左一右三。删掉二后分别余 $13$、$31$，标准化为 $12,21$，一棵是右链，一棵是左链。保留集合 $\{1,3\}$ 不是连续值域，删掉的根把两边都留下了，哪边先出现的信息原树未记。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

单节点先乘 $12$ 的树，置换展开为 $123,213,231$，因此是 $\mathbf P_{T(123)}+\mathbf P_{T(213)}$，后者包含中间两词。反序乘的词为 $123,132,312$，三者分属不同单词类，所以是 $\mathbf P_{T(123)}+\mathbf P_{T(132)}+\mathbf P_{T(312)}$。两积不同。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

从 $c_0=1$ 用递推逐项得到 $c_1=1,c_2=2,c_3=5,c_4=14,c_5=42$。树是平面的，左和右为具有固定身份的两个位置；即使两边同样大，也可以选择不同树形，而且交换两边通常改变整个形状，不应对交换取商。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

七节点树的非平凡子树大小为 $7,3,3$，故类大小 $7!/(7\cdot3\cdot3)=80$。若每个节点至多一个孩子，祖先关系是一条链，插入词只能有一种。若某节点左右子树都非空，其两边任取各自合法词后，至少有“左边全排在右边之前”和“右边全排在左边之前”两种合法交错；把这些次序在该子树之外作同样补全，就得到两个不同的合法全词。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

四个下理想大小分别是零至三，因为根一的右孩子三又有左孩子二，整个祖先关系是链。取根时，余下子树三、二标准化为 $21$；取根和孩子时，前半一、三标准化为 $12$。故 $\Delta V=1\otimes V+V\otimes1+u\otimes L+R\otimes u$。原来的 $(1,2)$ 部分是 $u\otimes L$，交换后变为 $u\otimes R$；$(2,1)$ 部分也相应改变。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

$u$ 是本原元，$S(u)=-u$；$R,L$ 的约化余乘都是 $u\otimes u$，所以 $S(R)=-R+u^2=L$，$S(L)=R$。再用正文中 $\Delta Y$ 的内部项：

$$
 S(Y)=-Y+u(R+L)-(R+L)u=-Y,
$$

因为 $R+L=u^2$。但是约化余乘的 $(1,2)$ 分量 $u\otimes(R+L)$ 非零，所以 $Y$ 不是本原元。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

只保留一个节点的下理想只能是根三。补集左子树二、一标准化为 $21$，右子树四为单节点。右因子 $Lu$ 是 $\mathbf F_{213}+\mathbf F_{231}+\mathbf F_{321}=Y+\mathbf P_{T(321)}$，故该双次数部分是 $u\otimes(Y+\mathbf P_{T(321)})$。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

依次看 $u\otimes R,u\otimes L,R\otimes u,L\otimes u$。若五列系数是 $(a,b,c,d,e)$，约化余乘为零恰要求

$$
 a+c+d=0,\quad b+c+e=0,\quad a+b+c=0,\quad c+d+e=0.
$$

解得 $b=d=-a-c$、$e=a$，自由量为 $a,c$。故一组基为 $A-B-D+E$ 与 $Y-B-D$。上述消元没有除以二，特征二只是把减号变成加号，维数仍为二。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

给某树的乘积系数，等于该树余乘中 $u\otimes R$ 的系数。对三字母词，这要求切掉首项后，第二和第三项递增。满足的是 $123,213,312$，分别属于三个树类；其中 $213$ 同类的 $231$ 不满足，不会令该类再多加一。故积为 $\mathbf P_{T(123)}^\vee+Y^\vee+\mathbf P_{T(312)}^\vee$。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

$u_\lambda u_\varnothing$ 要求选零子空间，商即整体，所以只当整体为 $\lambda$ 时贡献一。$u_\varnothing u_\lambda$ 要求商为零，这使子空间等于整体，同样只在整体型为 $\lambda$ 时贡献一。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

要商为二维零算子，所选线必须包含整体的 $\operatorname{im}T$。型 $(3)$ 的像有二维所以不可能；型 $(2,1)$ 的像本身是一条线，且在核里，给唯一选择。型 $(1,1,1)$ 的像为零，三维线数为 $q^2+q+1$。因此结果为 $u_{(2,1)}+(q^2+q+1)u_{(1^3)}$。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

由 $u_1^2=u_{(2)}+(q+1)u_{(1,1)}$ 以及前题，
$u_1^3=u_{(3)}+(2q+1)u_{(2,1)}+(q+1)(q^2+q+1)u_{(1^3)}$。对型 $(2,1)$ 先选一条稳定线：若取 $\operatorname{im}T$，商是二维零算子，后面有 $q+1$ 条线可选；其余稳定线位于二维核中，共 $q$ 条，各使商成为二阶块，后面只有一条稳定线。合计 $q+1+q=2q+1$。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

单个 $n$ 阶块是循环 $k[t]$ 模 $k[t]/(t^n)$，其子模对应包含 $(t^n)$ 的理想，故每个维数只有唯一子模，完整旗系数一。零算子时可任意选第一条线，再对商做同样的选择，逐维数相乘得到 $\prod_{r=1}^n (q^r-1)/(q-1)$。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

在四维零算子空间中，要求子空间是任一二维平面。先数张成平面的有序线性无关对，共 $(q^4-1)(q^4-q)$；每个平面内这样的有序对有 $(q^2-1)(q^2-q)$。相除为 $(q^2+1)(q^2+q+1)$。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

共轭列长度为 $4,3,1$。$j=1$ 有 $(q^4-q^3)/(q-1)=q^3$ 条，缩去一个一阶块，商为 $(3,2,2)$。$j=2$ 有 $(q^3-q)/(q-1)=q^2+q$ 条，把一个二阶块改为一阶，商为 $(3,2,1,1)$。$j=3$ 剩一条线，把三阶块改为二阶，商为 $(2,2,2,1)$。三数和为四维核中的总线数 $q^3+q^2+q+1$。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

这里只有两个二阶块，$\ker T=\operatorname{im}T$ 为二维，且 $T^2=0$。因此任意不变线都落在 $F_2\setminus F_3$ 所描述的层（即包含于 $F_2$ 而非 $F_3$），使两个二阶块里减短一个，商为 $(2,1)$。相应系数 $g^{(2,2)}_{(2,1),(1)}$ 为 $(q^2-1)/(q-1)=q+1$。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

$(2,1)'=(2,1)$，所以 $P_{(2,1)}=e_2e_1$，中间子空间是一条线 $G_1$，且包含 $\operatorname{im}T$。型 $(2,1)$ 的像恰为一条线，唯一合适；型 $(3)$ 的像为二维，不可能。零算子没有限制，任意一条线都可，共 $q^2+q+1$ 条。于是 $P_{(2,1)}=u_{(2,1)}+(q^2+q+1)e_3$。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

中间 $G_1$ 为二维，条件确是 $\operatorname{im}T\subseteq G_1\subseteq\ker T$，故只考虑平方为零的算子。型 $(2,2)$ 的像与核同为一个二维空间，只此一个选择。型 $(2,1,1)$ 的像一维、核三维，平面对应 $\ker T/\operatorname{im}T$ 中一条线，共 $q+1$ 个。型 $(1^4)$ 有任意二维平面，给 $(q^2+1)(q^2+q+1)$ 个。因此 $e_2^2=u_{(2,2)}+(q+1)u_{(2,1,1)}+(q^2+1)(q^2+q+1)e_4$。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

平方公式给 $u_{(2)}=e_1^2-(q+1)e_2$。用上一章立方公式以及 $u_{(2,1)}=e_2e_1-(q^2+q+1)e_3$，得 $u_{(3)}=e_1^3-(2q+1)e_2e_1+q(q^2+q+1)e_3$。同次数的标准单项式组成基，所以表达唯一。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

长度一为 $a,b$，长度二为 $ab$，长度三为 $aab,abb$，长度四为 $aaab,aabb,abbb$。都可逐项比较真后缀；Witt 公式在 $r=2$ 时给 $2,1,2,3$，故列表没有漏项。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

最后的 $a$ 是最小的非空后缀；任何以 $a$ 起头的更长后缀都有它作真前缀，而以 $b$ 起头的更大。去掉后剩 $babab$，最小后缀是 $ab$；再去掉剩 $bab$，最小后缀也是 $ab$；最后只剩 $b$。分解为 $b\cdot ab\cdot ab\cdot a$，确为非递增。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

$aab$ 比后缀 $ab,b$ 都小；$abb$ 比 $bb,b$ 都小。第二位即给 $aab<abb$，所以拼接引理说明 $aababb$ 是 Lyndon 词。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

五的非零 Möbius 项给 $L_r(5)=(r^5-r)/5$；六的四个除数对应符号正、负、负、正，给 $L_r(6)=(r^6-r^3-r^2+r)/6$。代入二分别得 $6,9$。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

最长的真后缀就是 $ababb$，它确为 Lyndon：比 $babb,bb,b$ 小；和 $abb$ 比前两位同为 $ab$，第三位为 $a$ 而后者为 $b$，仍更小。因此标准切分是 $a\cdot ababb$。$aab\cdot abb$ 虽也是两个顺序合格的 Lyndon 词拼接，但右块不是最长 Lyndon 真后缀，故不取。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

$aab$ 的标准切分为 $a\cdot ab$，故 $P_{aab}=[a,[a,b]]=aab-2aba+baa$；$abb$ 为 $ab\cdot b$，故 $P_{abb}=[[a,b],b]=abb-2bab+bba$。两者各自列出的第一个词都严格小于同式其他词，且系数一。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

中间词 $aba$ 的系数 $-2$ 在特征二变零，剩 $P_{aab}=aab+baa$。$P_{abb}$ 同理为 $abb+bba$。二者的最小词不同且系数仍为一，故依然线性独立。项消失并未消去首项。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

最长 Lyndon 真后缀为 $abb$，故 $P_{aabb}=[a,P_{abb}]$。展开得到 $aabb-2abab+2baba-bbaa$（两个 $abba$ 相消）。其中 $aabb$ 仍为最小词。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

$\gcd(2,2)=2$，所以维数为 $(\binom42-\binom21)/4=(6-2)/4=1$，相应 Lyndon 词是 $aabb$。$\gcd(3,1)=1$，维数为 $\binom43/4=1$，相应词为 $aaab$。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

前四层自由 Lie 维数依次为 $2,1,2,3$。四个度数一因子有五种有序幂；一个度数二加两个度数一有三种；两个度数二有一种；一个度数三加一个度数一有 $2\cdot2=4$ 种；单个度数四有三种。合计 $5+3+1+4+3=16$，与四字张量的 $2^4$ 个普通词相同。

</div>

## 第四十三章　张量 Hopf 代数的原始元

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

对每个字母分别选择放入左或右张量因子，并在各自因子中保留原顺序。全放一边得 $aba\otimes1+1\otimes aba$；单个字母放在左边共有 $a\otimes ba+b\otimes a^2+a\otimes ab$，单个放在右边给它们的对换。因此

$$
\Delta(aba)=aba\otimes1+1\otimes aba+
a\otimes(ba+ab)+(ab+ba)\otimes a+b\otimes a^2+a^2\otimes b.
$$

反转顺序仍是 $aba$，三次负号给 $S(aba)=-aba$；特征二时负号即正号。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

$z^3,w^9$ 都是原始生成元的迭代三次幂，故它们的和原始。$z^6$ 的混合项 $z^3\otimes z^3$ 系数为 $\binom63=20\equiv2\pmod3$。$z^3w^3$ 的余乘是两个原始公式的乘积，其中 $z^3\otimes w^3$ 的系数为 $1$。后二者不原始。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

四字母位置的普通 Lie 基下标是 $aaab,aabb,abbb$；字长二基是 $[a,b]$，字长一基为 $a,b$。所有符合 $4=2^j\deg b_i$ 的元素给出

$$
P_{aaab},\quad P_{aabb},\quad P_{abbb},\quad
[a,b]^2,\quad a^4,\quad b^4.
$$

后三者不是普通 Lie 元素：$[a,b]^2$ 的 PBW 阶数是二，$a^4,b^4$ 是四，普通 Lie 元素属于 $F_1$。甚至后三者的非零线性组合也不属于 $F_1$，因为同阶首项互不相同。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

令 $c=[a,b]$。它是两个字长二词的非零差（特征二时是和），所以字长二；它同时属于非零的 Lie 基方向，因而 PBW 阶数一。$c^3$ 的最高符号是交换多项式里的 $\overline c^{\,3}$，非零，故阶数三。实际余乘含混合项 $3c^2\otimes c+3c\otimes c^2$。特征三时两项消失；特征零时二者非零，且字长二与四对换的两个双次数不同，不能相消。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

每个次数 $n$ 的 Lie 基方向在原始空间贡献字长 $p^j n$ 的一项，对所有 $j\ge0$ 独立贡献。因此生成函数为 $\sum_{j\ge0}\sum_{n\ge1}L_r(n)t^{np^j}$；对固定总次数只会出现有限项。两字母特征二、字长六时仅 $j=0,1$，Witt 公式给

$$
L_2(6)=\frac{64-8-4+2}{6}=9,\qquad
L_2(3)=\frac{8-2}{3}=2.
$$

故维数为 $11$。

</div>

## 第四十四章　受限包络的截断 PBW 基

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

因为 $[x,x]=0$，先有 $[t x+y,x]=[y,x]$。再套一次括号得到
$[y,[y,x]]+t[x,[y,x]]$。常数项就是 $s_1$，一次项是 $2s_2$。在特征三中 $-1/2=1$，所以 $s_2=[x,[x,y]]$。从而

$$
(x+y)^{[3]}=x^{[3]}+y^{[3]}+[y,[y,x]]+[x,[x,y]].
$$

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

矩阵积满足 $x^2=x,\ xy=y,\ yx=0,\ y^2=0$，所以 $[x,y]=y$。归纳有 $(a x+b y)^m=a^m x+a^{m-1}b y$ 对所有 $m\ge1$ 成立，取 $m=p$ 即知受限幂留在原来的二维子空间，且 $x^{[p]}=x,\ y^{[p]}=0$。截断 PBW 给出基 $\{y^i x^j:0\le i,j<p\}$，故维数 $p^2$。普通包络中的交换关系写成 $xy=yx+y$；不能把矩阵实现中的 $yx=0$ 直接当作泛包络关系。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

普通包络是 $k[X]$，受限包络为 $k[X]/(X^p-\lambda X)$，原始空间仍是 $kX$。若 $\lambda=0$，$X$ 生成幂零理想，商为 $k$；任何常数项非零的元素都有有限几何级数逆元，故这是唯一极大理想。若 $\lambda\ne0$，定义多项式的导数为非零常数 $-\lambda$，所以各不可约因子只出现一次。由中国剩余定理，商是这些不可约因子对应的有限多个域的直积，不要求 $k$ 代数闭。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

按 $y<x$ 排序的基是 $1,y,x,yx$，自然表示将它们送到 $I,E_{12},E_{11},0$。前三个矩阵独立，张成全体上三角二阶矩阵；核恰是 $k\,yx$。$y,x$ 的像独立，因此 Lie 子空间的限制是忠实的，但包络多了非零乘积 $yx$，它在这个具体的矩阵实现中被压成零。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

自由受限性质给出唯一的映射取指定两个字母值。字长二基为 $a^2,[a,b],b^2$；两种平方映到 $e^{[2]}=0$，括号也映到 $[e,e]=0$。另定义普通线性映射：从张量词展开中取 $a,b,a^2$ 的系数之和，再乘 $e$。任意两个原始元余单位为零，故它们的交换子没有一次项；二次项来自它们的一次部分作交换子，而这没有 $a^2$ 系数。所以该映射杀掉全部交换子，是去往交换目标的普通 Lie 同态。它仍将 $a,b$ 各送到 $e$，却把 $a^2$ 送到 $e$ 而不是零，故不受限。

</div>

## 第四十五章题解

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

对任何二重张量 $x$，有
$(\Delta^J\otimes\operatorname{id})(x)=(J\otimes1)(\Delta\otimes\operatorname{id})(x)(J^{-1}\otimes1)$。代入 $x=J\Delta(h)J^{-1}$ 给
$$
 \begin{aligned}
 (\Delta^J\otimes\operatorname{id})\Delta^J(h)
 &=(J\otimes1)(\Delta\otimes\operatorname{id})(J)
 (\Delta\otimes\operatorname{id})\Delta(h)\\
 &\quad\cdot(\Delta\otimes\operatorname{id})(J^{-1})
 (J^{-1}\otimes1).
 \end{aligned}
$$
最后两个因子的顺序是 $(\Delta\otimes\operatorname{id})(J^{-1})(J^{-1}\otimes1)$，恰好为左端扭转因子 $T_L$ 的逆。若每个 $h$ 都满足 $J\Delta(h)=\Delta(h)J$，则直接得 $\Delta^J(h)=\Delta(h)$，整个余乘不变。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

两个字符在 $a$ 上的值分别为 $1,-1$，故 $e_+=(1+a)/2,\ e_-=(1-a)/2$。用 $a^2=1$ 直接得 $e_+^2=e_+,e_-^2=e_-,e_+e_-=0$，并且 $1=e_++e_-,a=e_+-e_-$。由 $\Delta(a)=a\otimes a$，
$$
 \begin{aligned}
 \Delta(e_+)
 &=\tfrac12(1\otimes1+a\otimes a)
 =e_+\otimes e_++e_-\otimes e_-,\\
 \Delta(e_-)
 &=\tfrac12(1\otimes1-a\otimes a)
 =e_+\otimes e_-+e_-\otimes e_+.
 \end{aligned}
$$
交叉项的符号相消，恰好对应两个字符乘积为指定字符的分解方式。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

在 $\mathbb F_2$ 中，两侧的余循环指数分别为
$p_1q_2+(p_1+q_1)r_2$ 与 $q_1r_2+p_1(q_2+r_2)$，展开后完全相同。任一变量为零时指数为零，所以这是归一化二阶余循环。每个 $p$ 的逆为自身，所以 $u_p=\sigma(p,p)=(-1)^{p_1p_2}$。它仅在 $p=(1,1)$ 时为负一，其余为一。因此
$$
 U=e_{00}+e_{10}+e_{01}-e_{11}
 =1-2e_{11},\qquad U^{-1}=U
$$
（最后一步由 $e_{11}^2=e_{11}$ 得到）。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

若 $G$ 交换，则 $\mathbb CG$ 与其二重张量代数都交换，因此 $J$ 与任意 $\Delta(h)$ 交换，新余乘等于原余乘。乘法、单位及余单位本来就不变。反极公式中 $U$ 是交换代数内的可逆元，所以 $US(h)U^{-1}=S(h)$。故完整 Hopf 结构不改变，不论所用归一化二阶余循环是否上同调平凡。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

原来取平凡余循环 $\sigma_0\equiv1$，即 $J_0=1\otimes1$。令 $t=\sum_\alpha\nu(\alpha)e_\alpha$，则 Fourier 幂等元的余乘公式给
$$
 J_\sigma=(t\otimes t)\Delta(t^{-1}).
$$
定义 $\Phi(h)=tht^{-1}$，为代数内自同构。对余乘有
$$
 \begin{aligned}
 \Delta^{J_\sigma}(\Phi(h))
 &=(t\otimes t)\Delta(t^{-1})\Delta(tht^{-1})
   \Delta(t)(t^{-1}\otimes t^{-1})\\
 &=(t\otimes t)\Delta(h)(t^{-1}\otimes t^{-1})
 =(\Phi\otimes\Phi)\Delta(h).
 \end{aligned}
$$
并且 $\varepsilon(t)=\nu(1)=1$，故 $\varepsilon(\Phi(h))=\varepsilon(h)$。因为两侧均为 Hopf 代数，双代数同构自动使反极对应（由卷积逆的唯一性），从而是所求 Hopf 同构。

</div>

## 第四十六章题解

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

取 $r=(1,0,0),s=(0,1,0)$，满足 $r+s=p$。其对应系数为 $c(r,s)=(-1)^{1(1+0)}=-1$，翻转项系数为 $c(s,r)=(-1)^{0(0+0)}=1$。两项属于不同的二重张量基元，系数不相等，所以该余乘的翻转并不等于自身，证实新 Hopf 代数不是余交换的。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

对任一 $s\in\mathbb F_2^3$，$z_rz_s=c(r,s)z_{r+s}$，$z_sz_r=c(s,r)z_{r+s}$。它们对所有 $s$ 相等当且仅当
$$
 r_1(s_2+s_3)=s_1(r_2+r_3)\quad\text{在 }\mathbb F_2\text{ 中}.
$$
分别取 $s=(0,1,0)$、$(1,0,0)$，得到必要条件 $r_1=0,r_2+r_3=0$；反过来这两个条件立即使等式恒成立。现在设一般中心元素为 $z=\sum_r\lambda_r z_r$。对固定 $s$，中心条件比较 $zz_s$ 与 $z_sz$ 的系数，由于 $r\mapsto r+s$ 为双射，互相不能抵消，故对每个非零 $\lambda_r$ 都要求上述条件对所有 $s$ 成立。满足者仅 $0,(0,1,1)$，故中心恰为它们对应基元所张的二维空间。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

在 $E_+$ 块中将 $E_+,XE_+,YE_+,XYE_+$ 依次映为
$$
 I,\quad
 P=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\quad
 Q=\begin{pmatrix}0&1\\1&0\end{pmatrix},\quad
 PQ=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$
直接得 $P^2=Q^2=I,QP=-PQ$，恰与 $X^2=Y^2=1,YX=-XY$ 一致。任意两个基单项的乘积都可以仅用这些关系化简回一个带符号基单项，因此映射在线性延伸后保持乘法。若 $aI+bP+cQ+dPQ=0$，对角给 $a+b=a-b=0$，非对角给 $c+d=c-d=0$，复数域特征零，所以四个系数全为零。四矩阵线性无关并张成四维矩阵代数，故得到代数同构。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

设余代数 $D=D_0\oplus D_1$，且 $g=g_0+g_1$ 群状。$\Delta(g)$ 仅有 $D_0\otimes D_0$ 与 $D_1\otimes D_1$ 中的分量；而 $g\otimes g$ 还分别在 $D_0\otimes D_1,D_1\otimes D_0$ 中含有 $g_0\otimes g_1,g_1\otimes g_0$。若两部分均非零，则这些纯张量均非零且来自不同直和分量，不能消去。因此只能有一个部分非零，且该部分本身满足群状恒等式。十六维例子中 $C_0$ 有八个群状元，$C_1^*$ 为两个二阶全矩阵代数的直和，没有到复数域的保单位同态，故 $C_1$ 没有群状元。原群代数具有十六个群状元，扭转后有八个，少了八个。Hopf 同构必须保持余乘及余单位，故双射群状元集合，因此两 Hopf 代数不可能同构。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

原张量的作用元是 $\Delta(h)$，目标扭转张量的作用元为 $\Delta^J(h)$。因为
$J\Delta(h)=\Delta^J(h)J$，从原张量到扭转张量的正确结构映射是 $J$；$J^{-1}$ 则是逆向映射。左结合时先把前两因子的原张量映到扭转张量，再把这一模与第三因子合并，其三重张量作用元为
$$
 (\Delta^J\otimes\operatorname{id})(J)(J\otimes1)
 =(J\otimes1)(\Delta\otimes\operatorname{id})(J).
$$
右结合相应为 $(1\otimes J)(\operatorname{id}\otimes\Delta)(J)$。归一化扭转方程正是二者相等；因此两种结合方式对应的张量结构映射一致。

</div>

## 第四十七章题解

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

翻转二重张量因子是代数自同构，所以 $R_{21}=J(J_{21})^{-1}$；进而
$$
 R_{21}R=J(J_{21})^{-1}J_{21}J^{-1}=1\otimes1.
$$
设 $x\in V\otimes_J W$。由共轭关系 $R\Delta^J(h)=\Delta^{J,\mathrm{op}}(h)R$，有
$$
 c_{V,W}(\Delta^J(h)x)
 =\tau\big(\Delta^{J,\mathrm{op}}(h)Rx\big)
 =\Delta^J(h)\tau(Rx)
 =\Delta^J(h)c_{V,W}(x).
$$
第二步用到了翻转后两项模作用也交换位置。故 $c_{V,W}$ 是模同态，且 $R$ 与翻转都可逆；此外 $R_{21}R=1$ 直接给两次编织为恒等。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

记 $\widetilde\Delta=\Delta^J$，第一条恒等式为 $(\widetilde\Delta\otimes\operatorname{id})(R)=R_{13}R_{23}$。将三重张量的头两个位置交换，左侧成为 $(\widetilde\Delta^{\mathrm{op}}\otimes\operatorname{id})(R)$，而右侧因交换位置使 $R_{13}$ 变成 $R_{23}$、使 $R_{23}$ 变成 $R_{13}$。张量位置交换是代数自同构，故乘积次序不反转，所得为 $R_{23}R_{13}$。另一方面共轭恒等式给
$$
 (\widetilde\Delta^{\mathrm{op}}\otimes\operatorname{id})(R)
 =R_{12}(\widetilde\Delta\otimes\operatorname{id})(R)R_{12}^{-1}
 =R_{12}R_{13}R_{23}R_{12}^{-1}.
$$
令两式相等并右乘 $R_{12}$，即得 $R_{12}R_{13}R_{23}=R_{23}R_{13}R_{12}$。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

若要求对所有 $q$ 有 $b(p,q)=1$，取 $q=(0,1,0)$ 得 $p_1=0$，取 $q=(1,0,0)$ 得 $p_2=0$。反过来，当这两个坐标都为零时指数对所有 $q$ 为零，所以全部这样的 $p$ 为 $(0,0,0),(0,0,1)$。其次
$$
 (p_1+p'_1)q_2+(p_2+p'_2)q_1
 =(p_1q_2+p_2q_1)+(p'_1q_2+p'_2q_1)
$$
在 $\mathbb F_2$ 中成立，将其作为 $(-1)$ 的指数即给所求乘性。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

按题目所给顺序，$c_{V,V}$ 的矩阵为
$$
 C=\begin{pmatrix}
 1&0&0&0\\
 0&0&-1&0\\
 0&-1&0&0\\
 0&0&0&1
 \end{pmatrix}.
$$
因此 $C^2=I_4,\operatorname{Tr}C=2$。因复数域特征零，$C^2=I$ 意味着 $C$ 可对角化且特征值只可能为 $\pm1$；正负重数满足 $m_++m_-=4,\ m_+-m_-=2$，求得 $m_+=3,m_-=1$。具体正空间由两个纯张量与两个混合张量的差张成，负空间由混合张量的和张成，这与直接计算矩阵一致。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

令 $a(\alpha,\beta)=\nu(\alpha)\nu(\beta)/\nu(\alpha\beta)$。因为 $X$ 交换，$a(\beta,\alpha)=a(\alpha,\beta)$，所以
$$
 b'(\alpha,\beta)
 =\frac{\sigma'(\beta,\alpha)}{\sigma'(\alpha,\beta)}
 =\frac{a(\beta,\alpha)}{a(\alpha,\beta)}
   \frac{\sigma(\beta,\alpha)}{\sigma(\alpha,\beta)}
 =b(\alpha,\beta).
$$
用到交换性的位置正是 $\alpha\beta=\beta\alpha$，这使得两侧余边界分母相同；若群不交换，不能直接断言该比率为一。

</div>

## 第四十八章题解

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

给两个张量元 $J,L\in H\otimes H$，分别对应泛函 $\omega,\theta$。由 $\Delta_B$ 与 $H$ 的乘法对偶，
$$
 (\omega*\theta)(f,g)=
 \sum\langle f_1\otimes g_1,J\rangle
 \langle f_2\otimes g_2,L\rangle
 =\langle f\otimes g,JL\rangle.
$$
现在假定 $\omega$ 有双侧卷积逆 $\overline\omega$，令 $L$ 为它对应的张量元。因卷积单位 $\varepsilon_B\otimes\varepsilon_B$ 对应 $1_H\otimes1_H$，所以 $JL$ 与 $LJ$ 的每一个张量配对都等于单位元的配对。有限维性保证非退化，故 $JL=LJ=1_H\otimes1_H$，即 $J$ 可逆且 $L=J^{-1}$。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

先由归一化及卷积逆知 $\overline\omega(1_B,f)=\varepsilon_B(f)$，因为与 $\omega(1_B,-)=\varepsilon_B$ 的卷积逆必须是 $\varepsilon_B$；同理 $\overline\omega(f,1_B)=\varepsilon_B(f)$。由 $\Delta_B(1_B)=1_B\otimes1_B$ 给
$$
 1_B\star f=\sum\varepsilon_B(f_1) f_2\varepsilon_B(f_3)=f,
$$
另一侧同理。对新乘积作用原余单位，由它对旧乘积的乘法性得到
$$
 \begin{aligned}
 \varepsilon_B(f\star g)
 &=\sum\omega(f_1,g_1)\varepsilon_B(f_2)\varepsilon_B(g_2)
          \overline\omega(f_3,g_3)\\
 &=\sum\omega(f_1,g_1)\overline\omega(f_2,g_2)
 =\varepsilon_B(f)\varepsilon_B(g).
 \end{aligned}
$$
第二步由余单位恒等式，第三步正是卷积逆关系。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

在普通群代数中，$\Delta_B^{(2)}(g)=g\otimes g\otimes g$，$h$ 也类似。卷积逆恒等式对群状元只有单项，给 $\omega(g,h)\overline\omega(g,h)=1$。故新乘积公式化为
$$
 g\star h=\omega(g,h)\,gh\,\overline\omega(g,h)=gh.
$$
群状元 $g,h$ 各自是群代数的一组基，因此由双线性性新乘法与原乘法处处一致。这与群代数余乘扭转可改变余乘并不矛盾，因为此处讨论的是普通群代数自身的标量乘法余循环变形。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

对 $t=s=1$，扭曲系数为 $(-1)^{p_1(q_2+q_3)}$。因此
$$
 f_{p,1}\star f_{q,1}=-f_{p+q,1},\qquad
 f_{q,1}\star f_{p,1}=f_{p+q,1}.
$$
两者不同，显示新乘法不交换。若 $t=0,s=1$，乘积公式中的 $\delta_{t,s}$ 为零，故 $f_{p,0}\star f_{q,1}=0$。两个陪集分量彼此乘积为零，但其中第二个分量内部是非交换代数。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

将余乘展开为 $\sum_{v+w=t} f_{p,v}\otimes f_{T^vp,w}$，则
$$
 \sum_{v+w=t}\frac{u_p}{u_{T^vp}} f_{T^vp,v}\star f_{T^vp,w}
$$
是所求左卷积。当 $t=1$，可能 $(v,w)=(0,1),(1,0)$，始终不同，因此每项均为零，恰好等于 $\varepsilon_B(f_{p,1})1_B=0$。当 $t=0$，两项来自 $(0,0)$ 与 $(1,1)$。前一项为 $f_{0,0}$，系数一。后一项的系数为
$$
 \frac{u_p}{u_{Tp}}\frac{\sigma(Tp,Tp)}{\sigma(p,p)}
 =\frac{u_p}{u_{Tp}}\frac{u_{Tp}}{u_p}=1,
$$
故为 $f_{0,1}$。总和 $f_{0,0}+f_{0,1}$ 正是单位，而 $\varepsilon_B(f_{p,0})=1$。因此左反极卷积恒等式在全部基元上成立。

</div>

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

**解。** 由编织余乘的直接展开减去两端本原型项，有
$$
 \widetilde\Delta(xy-u yx)
 =(1-uq^{-1})x\otimes y+(1-u)y\otimes x.
$$
自由张量代数中的 $x\otimes y$ 与 $y\otimes x$ 线性无关，所以本原性要求两个系数同时为零。第二个系数给 $u=1$，第一个继而给 $q=1$。当 $q\ne1$ 时不可能同时满足，故不存在这样的 $u$。这也是为什么必须保留混合根元而不能直接杀掉一个二次交换关系。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

**解。** 由 $yx=xy-z$ 及 $zx=q^{-1}xz$，
$$
 yx^2=(xy-z)x=x(xy-z)-zx=x^2y-(1+q^{-1})xz.
$$
另一方面利用 $yz=q^{-1}zy$，
$$
 y^2x=y(xy-z)=(xy-z)y-yz=xy^2-(1+q^{-1})zy.
$$
混合项系数均为 $-(1+q^{-1})$，只是正规基元分别为 $xz$ 与 $zy$。它们相应双次数为 $(2,1)$ 与 $(1,2)$，与两侧原词一致。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

**解。** 取 (49.8) 中 $a=2,b=1,c=1$，则
$$
 D_x(x^2zy)=q(1+q)xzy.
$$
而
$$
 D_y(x^2zy)=x^2z+s q x^3
 =x^2z+(q-1)x^3.
$$
第一项来自作用在末尾 $y$ 的偏导 $D_y(y)=1$；第二项来自作用在 $z$ 的偏导 $D_y(z)=s x$，并在越过右端 $y$ 时产生因子 $\chi(y,y)=q$。$D_y(x)=0$，所以左侧两个 $x$ 不直接提供任何贡献。两项已经按 $x,z,y$ 的顺序排列。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

**解。** 基元 $x^a z^b y^c$ 的双次数为 $(a+b,b+c)$。令它等于 $(3,2)$，得 $a=3-b,c=2-b$，所以 $b=0,1,2$。对应三个不同的基元为
$$
 x^3y^2,\qquad x^2zy,\qquad xz^2.
$$
由 $H_R(u,v)=\sum_{a,b,c\ge0}u^{a+b}v^{b+c}$，$u^3v^2$ 的系数正好枚举上述三个非负整数解，因此为三，与 PBW 基的直接列举一致。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

**解。** 总次数三意味着 $a+2b+c=3$，正规基元为
$$
 x^3,x^2y,xy^2,y^3,xz,zy.
$$
其中 $D_x$ 的非零作用为
$$
 [3]_q x^2,\quad [2]_q xy,\quad y^2,\quad qz
$$
分别来自 $x^3,x^2y,xy^2,xz$。四个输出基元不同，系数均非零（$q$ 非单位根），所以若 $D_x(r)=0$，这四个原基元系数必须为零。剩下 $r=\alpha y^3+\beta zy$。计算
$$
 D_y(r)=\alpha[3]_q y^2+\beta(z+s qxy).
$$
其中 $y^2,z,xy$ 是独立正规基元，且 $[3]_q\ne0$、$z$ 的系数就是 $\beta$。故 $D_y(r)=0$ 迫使 $\alpha=\beta=0$，完成证明。

</div>

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

**解。** 当 $q=-1$，$s=1-q^{-1}=2$，$N(N-1)/2=1$。公式 (50.3) 给
$$
 \Delta(z^2)=z^2\otimes1+1\otimes z^2-4x^2\otimes y^2.
$$
可以直接核对三个余乘项 $A=z\otimes1,B=2x\otimes y,C=1\otimes z$ 两两反交换，故所有混合交叉项相消，而 $B^2=4\chi(y,x)x^2\otimes y^2=-4x^2\otimes y^2$。在杀掉 $x^2,y^2$ 的商中，最后一项消失，因此 $\Delta(z^2)=z^2\otimes1+1\otimes z^2$，使 $z^2$ 成为本原元。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

**解。** $N=3$，截断 PBW 指数 $a,b,c$ 均取 $0,1,2$，故维数 $3^3=27$。总次数 $a+2b+c$ 最大取 $2+2\cdot2+2=8$，其唯一基元为 $x^2z^2y^2$。总次数二的非负解为 $(a,b,c)=(2,0,0),(1,0,1),(0,0,2),(0,1,0)$，对应 $x^2,xy,y^2,z$，全在截断范围内，故维数为四。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

**解。** 直接由递推关系 (50.5)，
$$
 yx^N=x^Ny-[N]_{q^{-1}}x^{N-1}z.
$$
因为 $q^{-1}$ 也是原始 $N$ 次单位根，$[N]_{q^{-1}}=(1-q^{-N})/(1-q^{-1})=0$，所以 $yx^N=x^Ny$。又 $zx^N=q^{-N}x^Nz=x^Nz$，故 $x^N$ 在三个生成元上均交换，是中央元素。这样它的倍数只能把 PBW 基元的 $x$ 指数提高 $N$，而不会在换序过程中产生更低 $x$ 指数的额外项。与 $y^N,z^N$ 的同样中心性结合，理想恰由越界基元张成，所以低于截断的正规基仍线性独立；只证明低指数基元张成而没有这一论证，不能推出维数为 $N^3$。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

**解。** $q=-1$、$s=2$，取 $a=b=c=1$ 代入 (49.8)：
$$
 D_x(xzy)=qz y=-zy,\qquad
 D_y(xzy)=xz+s q x^2=xz-2x^2.
$$
由于商中 $x^2=0$，第二式变为 $D_y(xzy)=xz$。按 $N=2$ 的截断 PBW 基，$zy$ 与 $xz$ 均为非零基元。因此 $xzy$ 的右槽次数一余乘不为零，而其总次数为四；若它本原，约化余乘应全为零，故它不是本原元。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

**解。** 在 $R_\infty$ 中，$x^N,y^N$ 都是中央本原元。故其生成理想为编织 Hopf 理想，且作为向量空间恰由 $x^a z^b y^c$ 中满足 $a\ge N$ 或 $c\ge N$ 的基元张成。商中的基仍允许 $0\le a,c<N$ 及任意 $b\ge0$，所以 $z^N$ 是其中一个非零基元。根据 (50.3)，在这个商中
$$
 \Delta(z^N)=z^N\otimes1+1\otimes z^N,
$$
因为含 $x^N\otimes y^N$ 的项已经消失。因此 $z^N$ 是总次数 $2N\ge4$ 的非零本原元。它生成的分次双边理想由本原性保持余理想条件，且完全在总次数至少 $2N$ 内，不影响次数一；故还可以继续商去这个理想。按 Nichols 代数是保留次数一的最大齐次 Hopf 理想商的定义，仅杀掉 $x^N,y^N$ 并不是最终 Nichols 商。

</div>

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

**解。** 群 $G=C_{MN}\times C_{MN}=C_6\times C_6$，阶为 $36$。Nichols 代数维数为 $3^3=27$，故玻色化维数为 $27\cdot36=972$。按 (51.7)，全部群状元正好为原群元素，数量为三十六。$X,Y,Z$ 的群次数分别为 $g,h,gh$，而总次数分别为一、一、二。群次数用于标记跨槽和斜本原方程，总次数用于分次与 PBW 度量，不是同一个对象。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

**解。** 在普通张量积中，
$$
 \begin{aligned}
 \Delta(XY)&=XY\otimes1+Xh\otimes Y+gY\otimes X+gh\otimes XY,\\
 \Delta(YX)&=YX\otimes1+Yg\otimes X+hX\otimes Y+hg\otimes YX.
 \end{aligned}
$$
因 $gY=Yg$ 且 $gh=hg$，相减时右槽 $X$ 的项完全抵消，末项为 $gh\otimes(XY-YX)$。又 $hX=q^{-1}Xh$，故剩余混合项为 $(1-q^{-1})Xh\otimes Y$。所以
$$
 \Delta(Z)=Z\otimes1+gh\otimes Z+(1-q^{-1})Xh\otimes Y.
$$

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

**解。** $g,h$ 不同，且各自阶至少二，因此 $1,g,h,gh$ 中与 $1$ 相异的三者也彼此不同。由 (51.8) 得
$$
 \begin{aligned}
 P_{1,g}(H)&=k(1-g)\oplus kX,\\
 P_{1,h}(H)&=k(1-h)\oplus kY,\\
 P_{1,gh}(H)&=k(1-gh),\\
 P_{1,1}(H)&=0.
 \end{aligned}
$$
混合根元 $Z$ 非零且总次数二，其余乘有额外项 $(1-q^{-1})Xh\otimes Y$，其中标量非零、两个张量因子均非零，因此不能满足 $\Delta Z=Z\otimes1+gh\otimes Z$；这也与第三个空间仅在次数零上非零一致。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

**解。** 群元 $a$ 为群状元，因此
$$
 \Delta(Xa)=\Delta(X)\Delta(a)
           =(Xa)\otimes a+ga\otimes Xa.
$$
故 $Xa\in P_{a,ga}(H)$，且由基可知它非零并在总次数一。由于反极反乘法，
$$
 S(Xa)=S(a)S(X)=-a^{-1}g^{-1}X.
$$
这正是对斜本原方程施加反极卷积恒等式得到的结果；若希望将群元素移至右侧，可再利用 (51.3) 进行标量换序。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

**解。** 例如 $\rho(g)=1$、$\rho(X)=x$，但 $gX=qXg$ 给
$$
 \rho(gX)=qx\ne x=\rho(g)\rho(X)
$$
（因 $q\ne1$ 且 $x\ne0$）。所以它不是代数同态。第 51.5 节用它只作余乘张量分量的线性投影：按玻色化公式，
$$
 (\rho\otimes\rho)\Delta_H(r\#a)
   =\sum r_{(1)}\otimes r_{(2)}=\Delta_R(r).
$$
若 $r\#a$ 满足某个普通斜本原方程，投影的两边立即得到编织本原方程，因为 $\rho(a)=\rho(b)=1$ 对群元成立。该推论使用的是线性投影与余乘公式，不需要投影保持普通代数乘法。

</div>

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

**解。** $N=3$ 时 $N(N-1)/2=3$，$q^{-3}=1$，且 $q^{-1}=q^2$。所以
$$
 \kappa=(1-q^2)^3=1-3q^2+3q^4-q^6=3(q-q^2).
$$
所需关系是
$$
 \begin{aligned}
 X^3&=\alpha(1-g^3),\\
 Y^3&=\beta(1-h^3),\\
 Z^3&=\gamma(1-g^3h^3)+3(q-q^2)\alpha\beta(1-h^3).
 \end{aligned}
$$
其中 $\alpha,\beta,\gamma\in k$。第三式多出修正项，因为 $Z^3$ 的余乘中除了斜本原项，还有 $\kappa X^3h^3\otimes Y^3$。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

**解。** $G_0,H_0$ 均为群状元，且相互交换，所以
$$
 \Delta(1-G_0H_0)
 =1\otimes1-G_0H_0\otimes G_0H_0
 =(1-G_0H_0)\otimes1+G_0H_0\otimes(1-G_0H_0).
$$
其相对于 $1,G_0H_0$ 的约化余乘为零。另一方面
$$
 \Delta(1-H_0)=(1-H_0)\otimes1+H_0\otimes(1-H_0),
$$
所以减掉 $(1-H_0)\otimes1+G_0H_0\otimes(1-H_0)$ 后，余下
$$
 (H_0-G_0H_0)\otimes(1-H_0)
 =(1-G_0)H_0\otimes(1-H_0).
$$
这正与 (52.3) 中混合项的张量形式相同，因此乘以系数 $\kappa\alpha\beta$ 就能匹配，而第一个元素自己不能提供这种修正。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

**解。** $N=2,M=3$ 时 $G_N=C_3\times C_3$，其群代数维数为九。三个提升关系都把中央多项式变量等同于该群代数中的元素，因此商中央子环仍同构于 $k[G_N]$，维数九。按 52.4 的自由基，$H_{\alpha,\beta,\gamma}$ 作为 $k[G_N]$ 模的自由秩为 $N^5=32$；所以提升代数的 $k$ 维数为 $9\cdot32=288$。也可直接由正规基 (52.6) 计数，得到 $2^3\cdot6^2=288$。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

**解。** 过滤基 (52.6) 的总次数为 $a+2b+c$，因为群元的次数为零，所以在总次数一处只能有 $(a,b,c)=(1,0,0)$ 或 $(0,0,1)$。每个选择都可以带任意 $g^ih^j$（$0\le i,j<MN$），给出 $(MN)^2$ 个独立基元。由关联分次的过滤基论证，全部次数一的维数恰为 $2(MN)^2$，与参数无关。这两个方向分别是 $X,Y$，而混合根元 $Z$ 在总次数二层，虽是一个新的 PBW 方向，却不是新的次数一生成元。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

**解。** $q=-1,N=2$ 给 $\kappa=(1+1)^2(-1)^{-1}=-4$。令 $G_0=g^2,H_0=h^2$，所需关系为
$$
 X^2=1-G_0,\qquad Y^2=1-H_0,\qquad
 Z^2=-4(1-H_0).
$$
根据 (52.3)，$Z^2$ 的相对于 $1,G_0H_0$ 的约化余乘为
$$
 -4(1-G_0)H_0\otimes(1-H_0).
$$
而 $-4(1-H_0)$ 的相同约化余乘，由习题 52-ex02 的计算，亦等于该式。故两者之差是 $G_0H_0$ 型斜本原元，关系相容。若只令 $Z^2=0$，则余乘方程会留下
$$
 -4(1-G_0)H_0\otimes(1-H_0).
$$
在仅完成 $X^2,Y^2$ 提升之后，群代数仍嵌入（与 52.4 同样的中央多项式参数代入，仅保留 $Z^2$ 为自由变量），因此 $G_0,H_0$ 都是非平凡的二阶群元，两个张量因子各非零，特征零又使 $-4\ne0$，故此障碍确实非零。它解释了为何修正项不可随意删除。

</div>

## 第五十三章习题解答

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

此时 $T=X^2Z^2Y^2$，总次数为 $2+4+2=8$。因为 $g,h$ 的阶均为三，
$$
 \Gamma=g^4h^4=gh,\qquad \theta(g)=q^{-2}=q,\qquad \theta(h)=1.
$$
所以所求左积分、右积分分别可取
$$
 \Lambda_\ell=T\sum_{i,j=0}^2 q^i g^i h^j,
 \qquad \Lambda_r=T\sum_{i,j=0}^2 g^i h^j.
$$
例如左乘 $g$ 时前式先获得因子 $q$，再把 $i$ 替换为 $i+1$，因子相互抵消；正次数根生成元左乘为零。后式右乘任意群元只重排各项，右乘根生成元为零。两者均非零，确实分别是积分。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

此时 $q=-1$，故 $\theta$ 恒为一，原代数的两条积分线由同一个非零元素 $T\sum_{a\in G}a$ 生成，所以 $H$ 幺模。

但 $g,h$ 的阶为四，且为独立循环群因子。故 $\Gamma=g^2h^2\ne1$，且 $\Gamma^{-1}=\Gamma$。由 (53.6)，
$$
 \lambda_\ell(Tg^2h^2)=1,\qquad \lambda_r(T)=1,
$$
两泛函各自在其余所有 PBW 基元上为零。由于这两个支撑位置不同，积分线不同，$H^*$ 不幺模。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

将积分元素代入定义，有
$$
 \lambda_r\left(T\sum_{a\in G}\theta(a)a\right)=\theta(1)=1,
 \qquad
 \lambda_\ell\left(T\sum_{a\in G}a\right)=1.
$$
第一式只读取群因素为一的顶次项，第二式只读取群因素为 $\Gamma^{-1}$ 的顶次项。另一方面 $T$ 的次数 $D=4(N-1)>0$，由于 $\varepsilon(X)=\varepsilon(Y)=\varepsilon(Z)=0$，每个 $Ta$ 的余单位为零，从而 $\varepsilon(\Lambda_\ell)=0$。左积分线一维且非零，因而其中不存在余单位取一的积分。由 Hopf 代数 Maschke 定理，$H$ 不半单。配对归一化与余单位归一化不能混同。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

在 (53.7) 中施加 $\lambda_\ell$ 于第一槽，只有 $Ta\otimes a$ 可能留下非零项，其他第一槽次数均小于 $D$。因此
$$
 (\lambda_\ell\otimes\operatorname{id})\Delta(Ta)
 =\lambda_\ell(Ta)a
 =\lambda_\ell(Ta)\Gamma^{-1}.
$$
最后一步因为 $\lambda_\ell(Ta)\ne0$ 仅当 $a=\Gamma^{-1}$。对于所有较低次数基元，左右两式都为零。按基线性延拓，得到 $(\lambda_\ell\otimes\operatorname{id})\Delta(u)=\lambda_\ell(u)\Gamma^{-1}$ 对任意 $u\in H$ 成立。取 $u=T\Gamma^{-1}$ 还表明右端的群状元被该等式唯一确定。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

由反极公式 $S(X)=-g^{-1}X$、$S(Y)=-h^{-1}Y$ 与反乘法性，
$$
 S^2(X)=q^{-1}X,\qquad S^2(Y)=q^{-1}Y,\qquad
 S^2(Z)=q^{-2}Z=-Z,\qquad S^2(g)=g,\quad S^2(h)=h.
$$
群状元 $p=g^{-2}h^{-1}$ 在 $X,Y,Z$ 上的共轭作用分别是 $q^{-1},q^{-1},q^{-2}$，在交换群 $G$ 上为恒等。因此 $S^2=\operatorname{Ad}_p$。$S^2$ 的阶为四（其在非零 $X$ 上即有此阶），故 $S^8=\operatorname{id}$ 且若 $d$ 为 $S$ 的阶，则 $d/\gcd(d,2)=4$。唯一可能为 $d=8$。

</div>

## 第五十四章习题解答

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

由 $q^3=1$ 和 (54.3)、(54.4) 得
$$
 \nu(g)=qg,\quad \nu(h)=h,\quad
 \nu(X)=q^{-1}X,\quad \nu(Y)=qY,\quad \nu(Z)=Z.
$$
使用乘法性，
$$
 \nu(T)=(q^{-1}X)^2Z^2(qY)^2=q^{-2}q^2T=T.
$$
所以虽然各生成元的作用不同，顶次根基元整体不变；群因素若非单位则另受 $\theta$ 缩放。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

$Xv=T$，故 $\lambda(Xv)=1$。使用正规化关系，
$$
 \begin{aligned}
 vX
 &=q^{-(N-1)}T
 -[N-1]_{q^{-1}}X^{N-2}Z^NY^{N-2}\\
 &=qT.
 \end{aligned}
$$
第二个等号用 $Z^N=0$ 和 $q^N=1$。于是 $\lambda(vX)=q$，且
$\lambda(Xv)=q^{-1}\lambda(vX)=\lambda(v\nu(X))$。因为该数值非零，确实验证了 $\nu(X)$ 中的比例为 $q^{-1}$，不是 $q$ 的相反方向约定。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

$wY=T$，故 $\lambda(wY)=1$。另一方面
$$
 \begin{aligned}
 Yw
 &=q^{-(N-1)}X^{N-1}Z^{N-1}Y^{N-1}
 -[N-1]_{q^{-1}}X^{N-2}Z^NY^{N-2}\\
 &=qT.
 \end{aligned}
$$
仍利用 $Z^N=0$。所以 $\lambda(Yw)=q=\lambda(wqY)$，与 $\nu(Y)=qY$ 精确一致。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

在 $N=2$ 时 $\nu=\operatorname{Ad}_p$，且 $p=g^{-2}h^{-1}=g^2h^3$ 是单位。右乘 $p^{-1}$ 是可逆线性映射，所以
$\mu(z)=\lambda(zp^{-1})$ 保持 Frobenius 配对的非退化性。再用 Nakayama 恒等式，
$$
 \mu(uv)=\lambda(uvp^{-1})=\lambda(vp^{-1}\nu(u))
 =\lambda(vup^{-1})=\mu(vu).
$$
所以 $\mu$ 是对称 Frobenius 泛函。在顶次基元上，
$$
 \mu(Ta)=\lambda(Tap^{-1})=\delta_{a,p}.
$$
唯一非零位置为 $Tg^2h^3$，其值为一。右乘群元不改变总次数，故其他所有低于最高次数的基元均具有值零。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

设正次数双边理想为 $I=\bigoplus_{d>0}H_d$。此处是未提升的分次代数，所以 $A=H/I\cong kG$。若存在任意 $p\in H^\times$ 使 $\nu(u)=pup^{-1}$，记商映射为 $\pi$，则在交换代数 $A$ 中
$$
 \pi(\nu(g))=\pi(p)\pi(g)\pi(p)^{-1}=\pi(g).
$$
然而 $\pi(\nu(g))=q^{-2}\pi(g)$，$\pi(g)$ 为单位且 $N>2$ 给 $q^{-2}\ne1$，矛盾。这只用单位在商中的像仍为单位，因此不限于群状元、不限于齐次元，更不要求已知 $H$ 的全部可逆元素。由对称代数判据，$H$ 不是对称代数。

</div>

## 第五十五章习题解答

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

此时 $T=XZY$，故
$$
 XT=X^2ZY=(1-G_0)ZY=ZY-ZYG_0.
$$
这两个正规基元的群标签不同，因为 $G_0=g^2\ne1$（$g$ 的阶为四），由 PBW 独立性得 $XT\ne0$。但 $G_0e_0=e_0$，所以 $XTe_0=0$。相应的群系数和 $\sum_{a\in G}\theta(a)a$ 在右乘或左乘 $G_0$ 与 $H_0$ 时不变，因此被乘 $e_0$ 固定。它与 $T$ 的乘积属于 $Ae_0$，故被 $X$ 左乘消去。对其他根元及右积分完全同理；群元的积分等式由群索引平移得到，不受这一提升关系影响。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

第 52 章已得到 $A$ 关于 $k[K]$ 的自由基
$X^aZ^bY^c g^ih^j$，五个指数均在 $0,\ldots,N-1$。秩为 $N^5$。因为 $e_0$ 是非零中央幂等元，且每个 $c\in K$ 满足 $ce_0=e_0$，$k[K]e_0=ke_0$。乘上 $e_0$ 后原自由分解变为 $N^5$ 个一维空间的直和。因此中央直因子的维数为 $N^5$，与 $M$ 无关。当 $N=3,M=2$ 时，这个维数为 $243$，而完整代数维数为 $4\cdot243=972$。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

此时 $g,h$ 均有阶六，
$$
 \Gamma=g^4h^4\ne1,\qquad
 \xi(g)=q^2\ne1,\qquad\xi(h)=1.
$$
$\Gamma$ 的两个独立群因子均为阶三，因此另有 $\Gamma$ 的阶为三。由于 $\xi\ne\varepsilon$，左积分不同时为右积分，故 $A$ 不幺模。另一方面 $\Gamma\ne1$ 使 (55.5) 中右积分泛函不能满足左积分槽位的公式（取 $u=T$ 即可看到差异），故 $A^*$ 也不幺模。这些判断对三个提升参数的所有取值成立。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

从 $u\notin F_{d-1}A$ 可在线性空间 $A$ 上选择线性泛函 $f$，使 $f|_{F_{d-1}A}=0$ 且 $f(u)=1$（先在 $F_{d-1}A$ 与 $u$ 的直和上指定，再扩充到基）。对任意 $i+j\le d$，由于 $d>0$，必有 $i<d$ 或 $j<d$。因而 $f\otimes f$ 在 $F_iA\otimes F_jA$ 上为零，所以在总过滤次数至多 $d$ 的整个子空间中也为零。但是 $(f\otimes f)(u\otimes u)=1$，这就证明了不属于该子空间。

若 $u$ 是群状元，则 $\Delta(u)=u\otimes u$，而过滤余乘保证左边属于上述总过滤次数至多 $d$ 的子空间，故 $d>0$ 不可能。过滤次数零的部分就是 $kG$。其中若 $u=\sum_{a\in G}u_a a$ 是群状元，比较不同群标签的张量系数得到 $u_au_b=0$ 对 $a\ne b$；余单位取一说明恰有一个非零系数，且该系数为一。故只可能为原群元素。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

由第 55.4 节的分类，$ga\ne a$，故
$$
 P_{a,ga}(A)=k(a-ga)\oplus kXa.
$$
其维数为二，括号中的两个元构成一组基。由于两个循环因子独立且 $N\ge2$，$gha$ 与 $a,ga,ha$ 都不同，所以
$$
 P_{a,gha}(A)=k(a-gha),
$$
维数为一，唯一列出的非零元构成基。具体取 $a=1$ 时，$\Delta(Z)$ 保留了余乘项 $(1-q^{-1})Xh\otimes Y$；$1-q^{-1}\ne0$，两因子由 PBW 基非零，故这项不能消失。因此 $Z$ 不是 $(1,gh)$ 型斜本原元。改变 $Z^N$ 的关系并不改变 $Z$ 本身余乘中的该项。

</div>

## 第五十六章习题解答

<div data-mb-solution="ch56-ex01-answer" data-mb-for="ch56-ex01">

因 $N=2$、$q=-1$，有 $T=XZY$。对于 $v=ZY$，
$$
 Xv=T,\qquad vX=Z(XY-Z)=-T-Z^2.
$$
第二式中的 $Z^2$ 是过滤次数零的中央群代数元素，不被 $\lambda$ 读取。于是 $\lambda(Xv)=1$、$\lambda(vX)=-1$，所以 $\lambda(Xv)=q^{-1}\lambda(vX)$。若 $v=T$，则
$$
 XT=\alpha(1-G_0)ZY,\qquad TX=-\alpha(1-G_0)ZY-XZ^2.
$$
左式和右式中的首项根次数为三，末项根次数为一，都低于 $D=4$，故 $\lambda(XT)=\lambda(TX)=0$。这具体演示了发生完整幂替换的项不能贡献最高泛函。

</div>

<div data-mb-solution="ch56-ex02-answer" data-mb-for="ch56-ex02">

$N=3$ 时 $q^3=1$。由 (56.2) 的乘法性，
$$
 \nu(X^3)=q^{-3}X^3=X^3,\qquad
 \nu(Y^3)=q^3Y^3=Y^3,\qquad \nu(Z^3)=Z^3.
$$
群幂同样有 $\nu(G_0)=\nu(g)^3=q^{-6}g^3=G_0$ 和 $\nu(H_0)=H_0$。因此 $\nu$ 固定 $1-G_0,1-H_0,1-G_0H_0$ 以及这些元素的任意标量线性组合。在三个提升关系中，左右两端分别固定，故关系被保持，包括 $Z^3$ 所需的混合根余乘修正项。

</div>

<div data-mb-solution="ch56-ex03-answer" data-mb-for="ch56-ex03">

设 $e=e_\chi$，将乘 $e$ 的生成元简记为原名。这里 $s=-1,t=1$，而 $\kappa=-4$。代入 (56.7) 得
$$
 g^2=-e,\quad h^2=e,\quad X^2=2\alpha e,
 \quad Y^2=0,\quad Z^2=2\gamma e.
$$
最后一式中的修正项因 $1-t=0$ 消失。直因子维数为 $2^5=32$。如果 $\alpha\ne0$，由于特征为零，$2\alpha\ne0$，故 $X\cdot (X/(2\alpha))=(X/(2\alpha))\cdot X=e$，即 $X^{-1}=X/(2\alpha)$（逆相对于单位 $e$）。

</div>

<div data-mb-solution="ch56-ex04-answer" data-mb-for="ch56-ex04">

展开 $e_\chi=M^{-2}\sum_{c\in K}\chi(c)^{-1}c$，用 $\lambda(Tc)=\delta_{c,1}$ 得
$$
 \lambda_\chi(Te_\chi)=\frac{\chi(1)^{-1}}{M^2}=\frac{1}{M^2}.
$$
这个数值相同不能推出直因子同构。例如取上题 $N=M=2$、$\alpha\ne0$。平凡特征直因子同构于 $M=1$ 的未提升代数，其有一维表示（根元送零，群元送一）。非平凡特征 $s=-1,t=1$ 的直因子没有任何一维表示：因为 $g$ 是单位且 $gX=-Xg$，一维表示中的标量 $X$ 必为零；但关系 $X^2=2\alpha e$ 强制它的平方非零。故两直因子不可能作为含幺代数同构，虽然上述泛函值一致。

</div>

<div data-mb-solution="ch56-ex05-answer" data-mb-for="ch56-ex05">

设有限维对称代数 $B$ 的对称 Frobenius 泛函为 $f$，$e$ 是非零中央幂等元。对 $u,v\in Be$，$f(uv)=f(vu)$，故其限制仍对称。若 $u\in Be$ 满足 $f(uv)=0$ 对所有 $v\in Be$ 成立，则任意 $w\in B$ 可写作 $we+w(1-e)$，且 $uw(1-e)=0$，所以 $f(uw)=0$ 对所有 $w\in B$ 成立。由非退化性 $u=0$；对称性保证另一槽也非退化。故 $Be$ 对称。

对于有限直积 $B=\prod_{i=1}^r B_i$，每个因子是相应的中央幂等直因子，因此 $B$ 对称蕴含每个非零因子对称。反向若每个因子都有对称 Frobenius 泛函 $f_i$，则定义 $f((u_i))=\sum_i f_i(u_i)$。直积乘法逐因子进行，故 $f(uv)=f(vu)$。若对所有 $v$ 有 $f(uv)=0$，令 $v$ 仅第 $i$ 个坐标非零，得到 $f_i(u_iv_i)=0$ 对所有 $v_i$ 成立，故每个 $u_i=0$。这证明配对非退化，从而直积为对称代数。

</div>
