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
