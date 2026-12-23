# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 三个点的分量模长平方和都为 $1$。对 $p$，有 $\sqrt{3}/2>1/2$，故按命题 1.2，它只在 $A$ 中。由命题 1.3 的逆式，
$$
F_A^{-1}(p)=\left(i,\frac{1}{2r}\right)=(i,r).
$$
对 $q$，有 $|z_2|=1>|z_1|=0$，它只在 $B$ 中，且 $F_B^{-1}(q)=(-1,0)$。这里需要取相位的是非零的第二分量，不是零分量。

对 $b$，两个模长都是 $r$，所以 $b\in T$，两块都包含它。两套坐标为
$$
F_A^{-1}(b)=(i,-1),\qquad F_B^{-1}(b)=(-1,i).
$$
按命题 1.5，$g(i,-1)=(-1,i)$，与直接计算相符。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 不能。对 $0<s<r$，取
$$
p_s=(\sqrt{1-s^2},s),\qquad p'_s=(\sqrt{1-s^2},is).
$$
两条路径都在 $S^3$ 中，且第二分量的模长是 $s<r$，所以按命题 1.2，它们都在 $A$ 中。它们在 $s\to0^+$ 时都趋于芯圆点 $(1,0)$，但所给相位函数沿第一条路径恒为 $1$，沿第二条恒为 $i$。连续延拓在 $(1,0)$ 的值不可能同时等于这两个极限。

命题 1.3 的圆盘坐标是 $z_2/r$，不是 $z_2/|z_2|$。沿上述两条路径，该坐标分别为 $s/r$ 与 $is/r$，都趋于 $0$。它保留了模长趋零的信息，并不要求给零分量指定相位。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 设 $0<a<1$，记 $b=\sqrt{1-a^2}$。由球面方程，$A_a$ 中有 $|z_1|\ge b>0$；$B_a$ 也可写为 $\{|z_1|\le b\}$，其中 $|z_2|\ge a>0$。取
$$
\begin{aligned}
F_{A,a}(u,w)&=(\sqrt{1-a^2|w|^2}\,u,\ aw),\\
F_{B,a}(v,\zeta)&=(b\zeta,\ \sqrt{1-b^2|\zeta|^2}\,v).
\end{aligned}
$$
两式都满足球面方程。第一式的第二分量模长至多为 $a$，第二式的第一分量模长至多为 $b$，所以各自进入所需的块。对应的逆式是
$$
\left(\frac{z_1}{|z_1|},\frac{z_2}{a}\right)
\quad\text{与}\quad
\left(\frac{z_2}{|z_2|},\frac{z_1}{b}\right).
$$
代回第一张参数图，根式变为 $\sqrt{1-|z_2|^2}=|z_1|$；代回第二张，根式变为 $\sqrt{1-|z_1|^2}=|z_2|$。两式都恢复原点 $(z_1,z_2)$。反过来，取所留分量的相位就恢复 $u$ 或 $v$，把圆盘分量除以原缩放倍数就恢复 $w$ 或 $\zeta$。各式都连续，且逆式的分母都非零，故两张参数图都是同胚。

交集由 $|z_2|=a$、$|z_1|=b$ 刻画。它在第一张参数图中对应 $|w|=1$，在第二张中对应 $|\zeta|=1$。此时两式分别是 $(bu,aw)$ 与 $(b\zeta,av)$。因为 $a,b>0$，同一点的两套坐标仍按 $(u,w)\mapsto(w,u)$ 对应。

当 $a=0$ 时，$A_0=\{(u,0):u\in S^1\}$，$B_0=S^3$，交集就是 $A_0$。第一式把整个圆盘因子压掉，第二式在盘边缘的 $z_2$ 为零，无法从那里恢复 $v$。当 $a=1$ 时，$A_1=S^3$，$B_1=\{(0,v):v\in S^1\}$，交集就是 $B_1$。这时 $b=0$，第二式压掉圆盘因子，第一式在盘边缘无法从 $z_1=0$ 恢复 $u$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 因为 $u\in S^1$，整数次幂 $u^k$ 连续且模长为 $1$，负整数次幂也有定义。因此 $H_k$ 保持圆盘坐标的模长，连续地把 $X$ 映到自身，并保持模型边界。它的逆是 $H_{-k}$，因为两次乘法的因子互逆。又有 $H_k(u,0)=(u,0)$，故芯圆逐点不动。

新坐标 $(u,w)$ 先经 $H_k$ 变成旧坐标 $(u,u^kw)$，再按命题 1.5 换到 $B$ 的坐标。所以新的边界配对是
$$
g_k(u,w)=(u^kw,u).
$$
新经线在新坐标中是 $(e^{it},1)$，在 $B$ 的边界坐标中便是 $(e^{ikt},e^{it})$。

为比较两个商空间，在 $X_A$ 上用 $H_k$，在 $X_B$ 上用恒等映射。因为 $g_k(x)=g(H_k(x))$，新粘法配成一对的点被送到旧粘法配成的一对。这给出 $Q_{g_k}\to Q_g$ 的映射，按定义 1.7，它在两份模型上的原像检验保证了连续性。反向在 $X_A$ 上用 $H_{-k}$，在 $X_B$ 上仍用恒等映射；等式 $g_k(H_{-k}(x))=g(x)$ 保证它也尊重识别并连续。两者互逆。因此 $Q_{g_k}$ 同胚于 $Q_g$，再由定理 1.8，同胚于单位 $S^3$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 从 $X_A$、$X_B$ 到 $S^1\times S^2$ 分别用
$$
\begin{aligned}
P_A(u,w)&=(u,(\operatorname{Re}w,\operatorname{Im}w,\sqrt{1-|w|^2})),\\
P_B(u,w)&=(u,(\operatorname{Re}w,\operatorname{Im}w,-\sqrt{1-|w|^2})).
\end{aligned}
$$
两个像分别是 $S^1$ 与闭上半球、闭下半球的乘积。每张图都是到其像的同胚：给定相应半球里的 $(x,y,z)$，逆映射保留第一坐标，并取 $w=x+iy$；球面方程和 $z$ 的符号保证代回时恢复 $z$。

两像覆盖 $S^1\times S^2$，交集是 $S^1$ 与赤道的乘积。两张图在赤道上的像相同，当且仅当两份模型中的 $u$ 与 $w$ 分别相同且 $|w|=1$。这恰好是例 1.9 的 $h_0$ 所规定的配对。因此两张图在商空间上给出双射，并由定义 1.7 的商拓扑得到连续性。

若取商空间中的闭集，它在两份模型中的原像各自闭。两张图把这些原像分别送到各自闭半球乘积中的闭集，而这两个半球乘积在 $S^1\times S^2$ 中也闭。因此整个像是两个闭集的并，仍然闭，逆映射连续。这就得到了所求同胚。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 行列式为 $2\cdot2-5\cdot1=-1$，式 (2.1) 给 $h_Q(u,w)=(u^2w^5,uw^2)$。代入 $(1,e^{it})$ 得 $(e^{5it},e^{2it})$，即 $m_A$ 变成 $2m_B+5\ell_B$；代入 $(e^{it},1)$ 得 $(e^{2it},e^{it})$，即 $\ell_A$ 变成 $m_B+2\ell_B$。两个芯圆分别给生成元 $x,y$，由 van Kampen 得群呈示 $\langle x,y\mid y^5=1,\ x=y^2\rangle$。用 $x=y^2$ 消去 $x$，得到 $\langle y\mid y^5=1\rangle\simeq\mathbb Z/5\mathbb Z$。这里 $c=5\ne0$；定理 2.5 给 $H_0,H_3$ 都为 $\mathbb Z$，$H_1=\mathbb Z/5\mathbb Z$，$H_2$ 及高于三次的同调为零。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 第一矩阵的下左项为零，边界映射是 $(u,w)\mapsto(u,u^3w^{-1})$。在圆盘内部不用倒数：取 $F(u,w)=(u,u^3\bar w)$。它留在 $X$ 中，且在 $|w|=1$ 时限制等于所求边界映射。再作一次同样变换，得到 $(u,u^3\overline{u^3\bar w})=(u,w)$，故 $F^{-1}=F$。第二矩阵把 $m$ 送成 $m+\ell$。$m$ 在实心环面内可用子午盘填上，然而 $m+\ell$ 在收缩到芯圆后是一条绕一周的圈，代表 $\pi_1(X)\simeq\mathbb Z$ 的非零元，不能填盘。若有延拓，应把子午盘映成一个为新边界圈填盘的映射，矛盾。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 两个行列式都是 $-1$，且
$$
Q_1^{-1}Q_2=
\begin{pmatrix}-2&1\\7&-3\end{pmatrix}
\begin{pmatrix}3&10\\7&23\end{pmatrix}
=\begin{pmatrix}1&3\\0&1\end{pmatrix}.
$$
右边在 $A$ 块上可由 $F_A(u,w)=(u,u^3w)$ 延拓。构造从 $h_{Q_2}$ 粘合空间到 $h_{Q_1}$ 粘合空间的映射，在 $A$ 按 $F_A$、在 $B$ 按恒等。若原来识别 $z$ 与 $h_{Q_2}(z)$，则新空间恰识别 $F_A(z)$ 与 $h_{Q_1}(F_A(z))=h_{Q_2}(z)$；因此映射能沿边界拼起来。用 $F_A^{-1}(u,w)=(u,u^{-3}w)$ 和 $B$ 侧的恒等构造连续逆，证得确可在 $B$ 块上取恒等。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 写原矩阵为 $Q=\begin{pmatrix}q&b\\p&d\end{pmatrix}$，有 $q d-p b=-1$。交换源块与目标块后，实际配对成为 $h_{Q^{-1}}$，并没有改变原先识别的点对。计算
$$
Q^{-1}=\begin{pmatrix}-d&b\\p&-q\end{pmatrix}.
$$
于是新第一列为 $(q',p)$，$q'=-d$，满足 $q q'=-q d=1-p b$，所以 $q q'\equiv1\pmod p$。这只证明了一类有特定模同余关系的参数可以给同胚空间。它没有证明任意两个同一个 $p$ 的参数都给同胚空间；例如在模 $7$ 中，从 $1$ 取逆或加减 $7$ 不会得到 $2$。不能由此判定这两个具体空间是否同胚，因为这不是一个必要充分的分类判据。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** $3\cdot5=15\equiv1\pmod7$，故取 $j=5$。在例题 2.6 中的边界公式给
$$
(V,Z)=(U^3W^7,U^{-2}W^{-5}),\qquad
Q=\begin{pmatrix}-5&-2\\7&3\end{pmatrix}.
$$
其行列式为 $-15+14=-1$，第一列表示 $-5m_B+7\ell_B$。同胚型按定义 2.4 可把 $q$ 加上 $7$，得到 $M(7,2)$。因为子午线像在芯方向上的系数是 $7$，定理 2.5 给基本群 $\mathbb Z/7\mathbb Z$。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 将添入的实心环面看成 $S^1\times D^2$。在 $0$ 端由配对的逆映射把 $T^2\times[0,1]$ 的环面坐标搬到这块的边界上，再把这个筒看成半径从 $1$ 到 $2$ 的外领圈。整个空间同胚到第一坐标仍为 $S^1$、第二坐标为半径 $2$ 的闭盘的乘积，故是实心环面。填充前 $\pi_1$ 是 $\mathbb Z^2$；填充后依 (3.1) 是 $\mathbb Z^2/\mathbb Zs$。由于 $\det(s,t)=2\cdot2-3\cdot1=1$，在这个商中 $t$ 的像 $[t]$ 自由生成。求出
$$
(1,0)=2s-3t,\qquad (0,1)=-s+2t.
$$
两端最初采用相同的环面因子坐标，填充前这两条圈在任一端的像一致。因此在余下边界上，$(1,0)$、$(0,1)$ 的像分别为 $-3[t]$、$2[t]$，按乘法记法是生成元的 $-3$ 次幂和 $2$ 次幂。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 第二个斜率逐个代入例题 3.6 的行列式：
$$
\det\bigl((3,5),(-1,2)\bigr)=6+5=11,\qquad
\det\bigl((3,5),(1,2)\bigr)=6-5=1,\qquad
\det\bigl((3,5),(-3,-5)\bigr)=-15+15=0.
$$
因此三个基本群依次是 $\mathbb Z/11\mathbb Z$、平凡群和 $\mathbb Z$。第二个填充的斜率在第一块新添实心环面内的经线系数为 $1$，所以属一粘合给 $S^3$。第三个填充的斜率与第一斜率只差整体反向，第二次粘合仍是子午对接，得到 $S^1\times S^2$。第一个是 $p=11$ 的透镜空间，不可能是后面两者中的任意一个，因为基本群不同。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 例题 3.5 把这四次填充分别化为 $M(5,2)$、$M(5,-3)$、$M(0,1)$ 和 $M(1,-3)$，最后一项先把两个系数同时取反。前两个经线坐标系只需作一次 (2.3) 的扭转：对 $M(5,-3)$ 的目标块，用 $a=d=1,b=1$ 的边界重参数化，把 $-3m+5\ell$ 送成 $2m+5\ell$。故两个空间同胚；其基本群都为 $\mathbb Z/5\mathbb Z$。第三项是 $S^1\times S^2$，基本群为 $\mathbb Z$；第四项同胚于 $M(1,0)=S^3$，基本群平凡。也可直接用 (2.4) 检查四个基本群，不需要仅凭 $H_1$ 猜测它们。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** $\iota_{E*}(\ell')=\iota_{E*}(\ell+n\mu)=(k+n)u$，因此从新标记算出的首选经线是 $\ell'-(k+n)\mu=\ell-k\mu$，没有变。原斜率变成
$$
p\mu+q\ell=(p-nq)\mu+q\ell'.
$$
但是在首选基 $(\mu,\lambda)$ 中，它是 $(p+kq)\mu+q\lambda$，因为 $\ell=\lambda+k\mu$。用新乘积经线算也给 $(p-nq)+(k+n)q=p+kq$。所以杀掉的外部一次同调元素是 $(p+kq)u$，而不是旧乘积坐标中的 $p u$。式 (3.4) 里的 $p$ 始终指相对于首选基的子午系数；换用任意经线必须先改到首选基。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 在给定群中，$x^2=y^3$ 同时与 $x,y$ 交换，故是中心元。斜率 $\mu+\lambda$ 从边界送到乘积 $\mu\lambda=\mu x^2\mu^{-6}=x^2\mu^{-5}$。由 (3.1)，填充群为
$$
G=\langle x,y\mid x^2=y^3,\quad x^2=(xy^{-1})^5\rangle.
$$
设 $a=(1\,2)(3\,4)$、$b=(1\,3\,5)$。$a^2=b^3=1$。先作 $b^{-1}$ 再作 $a$，得到 $ab^{-1}=(1\,5\,4\,3\,2)$，故 $(ab^{-1})^5=1$。这两条关系与呈示相符，得到 $G\to S_5$ 的非平凡同态，因为生成元 $x$ 的像 $a$ 不恒等。无需证明这个同态满射，就能知道 $G$ 不是平凡群。

用 (3.4)，首选坐标的子午系数为 $1$，所以填充的一次同调为零。也可直接交换化验算：第一条关系给 $2x=3y$，以 $u=x-y$ 记生成元时有 $x=3u,\ y=2u$；第二条给 $6u=5u$，故 $u=0$。因此群虽非平凡，交换化却平凡。$S^3$ 的基本群平凡（例如对第一章的交换配对应用定理 2.5），所以这个填充不可能同胚于 $S^3$。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解答。** 用例题 4.2 的半球接合，新的属为 $g+1$，分割面上各侧的子午线在原有区域和新增环面区域内分别画出。原有交叉矩阵不变，不同区域间没有交叉；因为 $M(1,0)$ 的子午线配对是一次经线，新增块为 $(1)$（反向取定向时也可写成 $(-1)$）。故新矩阵是 $D\oplus(1)$。这个一维块在整数上可逆，核与余核均为零，所以 $\ker(D\oplus(1))\cong\ker D$，$\operatorname{coker}(D\oplus(1))\cong\operatorname{coker}D$。第二章给出 $M(1,0)=S^3$，与 $S^3$ 作连通和没有改动原流形；同一个流形已经有两个不同尺寸的分解矩阵，因而从给定尺寸不能断言它就是最小属数。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解答。** 两个属一块分别给 $(0)$ 与 $(6)$，所以取 $D=\operatorname{diag}(0,6)$。其余核是 $\mathbb Z\oplus\mathbb Z/6$，核是 $\mathbb Z(1,0)$，由定理 4.1 得
$$
H_0=H_3=\mathbb Z,\qquad
H_1=\mathbb Z\oplus\mathbb Z/6,\qquad H_2=\mathbb Z,
$$
更高次为零。右侧基 $\beta_1,\beta_2$ 中，核生成元 $(1,0)$ 对应 $M(0,1)$ 的子午线 $\beta_1$。它在左图上的粘合斜率是左侧子午线（可取同方向），左、右都能用横盘填住。在这两个横盘的边界上将它们粘起来可得一张球面；把球面在分割面处分开，Mayer–Vietoris 的连接同态正给共同边界这条子午线类（至多差一个整体符号）。这解释了核的几何意义，不只是一个秩的计算。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解答。** 第一组交叉矩阵为 $\operatorname{diag}(2,6)$，已经满足 $2\mid6$，所以 $H_1\cong\mathbb Z/2\oplus\mathbb Z/6$。每个元素的阶都整除 $\operatorname{lcm}(2,6)=6$，没有十二阶元素。第二组为 $\operatorname{diag}(3,4)$，最大公因数 $1$、行列式绝对值 $12$，Smith 因子为 $1,12$，所以 $H_1\cong\mathbb Z/12$。在未作 Smith 化简的直和 $\mathbb Z/3\oplus\mathbb Z/4$ 中，元素 $(1,1)$ 的阶就是 $12$。两群元素数相同，却有不同的最大元素阶，因而不同构。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解答。** 每条横穿环形邻域的有向弧，扭转后相对于原弧多出一圈 $\alpha_k$ 或其反向，符号由横穿方向与扭转方向共同决定。因此扭转在同调上的公式为
$$
T(v)=v+\varepsilon(v\cdot\alpha_k)\alpha_k
$$
（$\varepsilon=\pm1$ 取决于符号约定和转向；交换交叉数的两输入也只会换该符号）。于是
$$
\alpha_i\cdot T(\beta_j)=
\alpha_i\cdot\beta_j+\varepsilon(\beta_j\cdot\alpha_k)(\alpha_i\cdot\alpha_k)
=\alpha_i\cdot\beta_j
$$
，因为左侧子午线互不相交。更内在地说，$T(v)-v\in L_\alpha$，所以在取商到 $G/L_\alpha$ 后，变化后的右侧关系子群的像与原来一样；且 $T$ 保持 $L_\alpha$，所以 $L_\alpha\cap T(L_\beta)=T(L_\alpha\cap L_\beta)$。这给出 (4.2) 两个读数保持的原因，无论 $\varepsilon$ 取何值。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解答。** 左右两块的同调在域系数下也是一批自由坐标，分割面上用同一批曲线约化，Mayer–Vietoris 的推导给 $H_1=\operatorname{coker}D$、$H_2=\ker D$（改在该域看矩阵）。在 $\mathbb F_2$ 中矩阵为零，核和余核维数都是 $2$；在 $\mathbb F_3$ 中矩阵第一行为 $(1,2)$、第二行是零，秩一，两者维数都是 $1$；在 $\mathbb F_5$ 中行列式 $-12$ 非零，都是零。整数的零核只说明在 $\mathbb Z^2$ 中没有非零整数向量被送到严格的零；模 $p$ 后只要矩阵像被 $p$ 整除就会进入核，故模 $p$ 可能出现新向量。例如模三时 $(1,1)$ 被送到 $(6,6)$，在整数中不是零，在模三中却为零。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解答。** 两种情形在 $H_0(S^2)$ 上都作用为恒等，$H_1(S^2)=0$，所以 $H_0(T_f)=H_1(T_f)=\mathbb Z$。恒等映射在 $H_2(S^2)$ 上为 $+1$，于是由 (5.4)，$H_2(T_{\mathrm{id}})=H_3(T_{\mathrm{id}})=\mathbb Z$。这就是可定向的积 $S^2\times S^1$。反足在 $H_2(S^2)$ 上为 $-1$，因为它由三维球上的 $-I$ 限制而来，三维行列式为负。此时 $I-f_{*,2}$ 是乘 $2$，故
$$
H_2(T_f)=\mathbb Z/2,\qquad H_3(T_f)=0.
$$
两者在三次以上均无同调。反足反转球面取向，所以反足映射环面不可定向。

反足没有不动点，不能直接用固定不动基点得到的直柱闭路写 (5.3)。但 $S^2\times\mathbb R$ 在两种情况下都单连通，故 (5.2) 给的就是普遍覆盖，其覆盖变换群为无限循环群。因此两个基本群都为 $\mathbb Z$，虽然流形的同调和定向性并不相同。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解答。** 两矩阵都在 $SL_2(\mathbb Z)$ 中，迹都是 $-2$。$A-I=-2I$ 的 Smith 因子为 $2,2$。而
$$
B-I=\begin{pmatrix}-1&-1\\1&-3\end{pmatrix}
$$
的元素最大公因数为 $1$，行列式为 $4$，所以 Smith 因子为 $1,4$。代入 (5.7)，
$$
H_1(T_A)=\mathbb Z\oplus(\mathbb Z/2)^2,\qquad
H_1(T_B)=\mathbb Z\oplus\mathbb Z/4.
$$
两矩阵减去单位阵都满秩，故 $H_2(T_A)=H_2(T_B)=\mathbb Z$。两个 $H_1$ 的挠子群一个没有四阶元素，一个有，因此一阶同调已能排除两丛总空间同胚。同样的迹在这里只决定挠子群的大小 $4$。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解答。** 线性自同胚固定环面原点，且按列读 $A_k$ 得 $u\mapsto u$、$v\mapsto u^k v$。从 (5.3) 得到表示
$$
\pi_1(T_{A_k})=
\langle u,v,\sigma\mid uv=vu,\ \sigma u\sigma^{-1}=u,\
\sigma v\sigma^{-1}=u^k v\rangle .
$$
命题 5.1 保证纤维群 $\mathbb Z^2$ 单射，故 $u^k\ne1$。由 $\sigma v\sigma^{-1}v^{-1}=u^k$，基本群不交换。交换化后唯一额外的整数关系是 $k[u]=0$；$[v]$ 和 $[\sigma]$ 无关系，因此 $[u]$ 的阶恰为 $|k|$，当 $|k|=1$ 时它就是零类。总群为 $\mathbb Z^2\oplus\mathbb Z/|k|$，与矩阵算法吻合。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解答。** 由 (5.2) 取覆盖变换的二次幂或四次幂，得到单值变换分别为 $A^2=-I$ 和 $A^4=I$。原矩阵 $A-I$ 的行列式为 $2$，元素最大公因数为 $1$，所以
$$
H_1(T_A)=\mathbb Z\oplus\mathbb Z/2,\qquad H_2(T_A)=\mathbb Z.
$$
两层覆盖的 $A^2-I=-2I$，故其 $H_1=\mathbb Z\oplus(\mathbb Z/2)^2$、$H_2=\mathbb Z$。四层覆盖的差矩阵为零，故其 $H_1=\mathbb Z^3$、$H_2=\mathbb Z^3$。事实上 $A^4$ 是作为线性映射的恒等，不只是诱导同调上的恒等，所以四层覆盖的端面直接按原位置粘，确为 $T^2\times S^1$。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解答。** 在 $H_1(T^2)$ 上，$f_*$ 为 $\operatorname{diag}(1,-1)$，$I-f_{*,1}=\operatorname{diag}(0,2)$，核为 $\mathbb Z$、余核为 $\mathbb Z\oplus\mathbb Z/2$。在 $H_2(T^2)$ 上 $f_*$ 取负，$I-f_{*,2}$ 乘 $2$，核零、余核 $\mathbb Z/2$。从 (5.4) 得
$$
H_0=\mathbb Z,\qquad H_1=\mathbb Z^2\oplus\mathbb Z/2,\qquad
H_2=\mathbb Z\oplus\mathbb Z/2,\qquad H_3=0,
$$
更高次为零。这里 $H_2$ 的短正合列以自由群 $\mathbb Z$ 为商，所以可作阿贝尔群分裂。

映射环面的等价关系不改变第一坐标 $z$，故
$$
[(z,w),t]\longmapsto \bigl(z,[w,t]\bigr)
$$
把 $T_f$ 同胚到 $S^1\times T_{\mathrm{conj}}$，逆由反向组合坐标给出。$T_{\mathrm{conj}}$ 是圆周按反射作成的映射环面：把圆周先写为区间两端相合，再将顶底以反向粘合，得到 Klein 瓶的方形模型。因此这个总空间是圆周与 Klein 瓶的积，纤维定向随底圆一周反转，三维总空间不可定向，和 $H_3=0$ 一致。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。** 两函数的度数都是 $3$，因为 $2\sin\theta$ 在一整周中的增量为零。在外块用恒等，在盘块的极坐标 $(re^{i\theta},u)$ 用
$$
(re^{i\theta},u)\longmapsto
(re^{i\theta},\,e^{2ir\sin\theta}u).
$$
相位因子在 $r=0$ 取值 $1$ 并连续，反向将指数取负即可。外侧读数由 $\gamma_1e^{2i\sin\theta}=\gamma_0$ 恰好吻合，所以这是从 $\gamma_0$ 粘法到 $\gamma_1$ 粘法的主丛同构。由 $g=2,e=3$，一阶同调是 $\mathbb Z^4\oplus\mathbb Z/3$，且无截面。$\bar z^3$ 的度数为 $-3$，与 $3$ 不同，所以即使它们的一阶同调相同，也不是覆盖定向底面恒等的主丛同构。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。** 写 $\mu_4=\{t\in S^1:t^4=1\}$。对 $z\in S^1$ 定义商丛的作用 $[p]\cdot z=[pt]$，其中 $t^4=z$。换根或换 $p$ 的代表元只会在轨道内改动，故定义良好；局部相位坐标把它写成乘法。原坐标 $(x,u)$ 到商坐标是 $(x,u^4)$，所以它是四层覆盖：在新圆的短弧上有四条不交的连续四次根分支，分别给出四张逆图。跨盘边界由 $u_B=\gamma u_D$ 变成 $u_B^4=\gamma^4u_D^4$，所以新丛拼接整数为 $4(-2)=-8$，一阶同调为 $\mathbb Z^2\oplus\mathbb Z/8$。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。** 在目标环面选一个足够小的盘 $D$，其完整逆像由六个不交的盘构成：第一坐标有三种逆分支，第二坐标有两种。在原丛的盘外截面和盘内截面上作拉回，得到六处的拼接函数 $\gamma\circ F$。每个逆像盘到 $D$ 都是定向反转的局部同胚，因坐标线性部分为 $\operatorname{diag}(3,-2)$；所以按正向读取每个逆像盘的边界，$F$ 的边界度数为 $-1$。每盘贡献 $-2$，多盘相加得 $-12$。因此一阶同调为 $\mathbb Z^2\oplus\mathbb Z/12$。负号来自底面定向，每条纤维本身的正向没有反转。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。** 由 $[a,b]=h^{-e}$ 得 $ba=abh^e$，而 $h$ 居中。反复交换相邻生成元，并对负幂使用同一关系的逆，得到 $b^n a^{m'}=a^{m'}b^n h^{e n m'}$。所以每个词都能重排成所给形式，乘法为
$$
(m,n,k)(m',n',k')=(m+m',\,n+n',\,k+k'+e n m').
$$
若两个标准词相等，先投影到 $\pi_1(T^2)=\mathbb Z^2$ 得 $m,n$ 相同；再用定理 6.3 中 $h$ 的无限阶得到 $k$ 相同。这证明唯一性。分别与 $a$、$b$ 作乘法比较，居中的充要条件是 $en=em=0$。由 $e\ne0$，中心恰为 $\langle h\rangle$。任意两标准词的交换子等于 $h^{e(nm'-n'm)}$，而 $[a,b]=h^{-e}$，故交换子子群等于 $\langle h^e\rangle$。所以交换化确实让纤维从无限阶变为阶 $|e|$。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解。** 主丛在每块的底面方向和纤维方向都相容，边界过渡保持这两种方向，所以总空间闭、连通且可定向。故 $H_0(P;\mathbb Z)=H_3(P;\mathbb Z)=\mathbb Z$，高于三维的同调为零。对偶把 $H_2(P;\mathbb Z)$ 同构到 $H^1(P;\mathbb Z)$。泛系数正合列最左项是 $\operatorname{Ext}^1_{\mathbb Z}(H_0(P;\mathbb Z),\mathbb Z)=0$，所以
$$
H_2(P;\mathbb Z)\cong
\operatorname{Hom}(H_1(P;\mathbb Z),\mathbb Z)
\cong
\begin{cases}
\mathbb Z^{2g}, & e\ne0,\\
\mathbb Z^{2g+1}, & e=0.
\end{cases}
$$
$H_1$ 则如 (6.6)。有限群到无挠群 $\mathbb Z$ 的每个同态都为零，故 $H_1$ 的有限循环因子在这一步消失，而不是在 $H_2$ 中另添一个循环因子。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** 第一组给 $c=-\mu-2\lambda$、$h=3\mu+5\lambda$，故 $5c+2h=\mu$。底盘坐标为 $w^5u^{-3}$。取 $F(w,u)=(wu,u)$，它的逆是 $(w,u)\mapsto(wu^{-1},u)$。第一组作用先转动再用 $F$，结果为 $(t^{3+5}wu,t^5u)$，等于第二组先用 $F$ 再转动；新底坐标为 $(wu)^5 u^{-8}=w^5u^{-3}$。第一组边界角度 $(\theta,\eta)$ 对应 $(w,u)$ 的两个指数（除去 $2\pi i$）分别为 $-\theta+3\eta$、$-2\theta+5\eta$。用 $F$ 后第一指数变为 $-3\theta+8\eta$，第二不变，正是第二组参数式。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 由 $7-2k_1=1$ 和 $-4-3k_2=2$，取 $k_1=3,k_2=-2$。总和为零要求 $k_3=-1$，于是 $\beta_3'=2-(-1)=3$。这组整数由引理 6.1 可实现，并且前两者的规范余数唯一。故新的数据为 $(2,1),(3,2),(1,3)$，而
$$
\varepsilon=\frac72-\frac43+2=\frac16(21-8+12)=\frac{25}{6}
=\frac12+\frac23+3.
$$
若保持前两个规范值，$k_1,k_2$ 已固定；要让第三个系数变成零得改用 $k_3=2$，此时总和为 $3$ 而不是零，不能由一个外块截面变化产生。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** 在余下生成元的交换群中，$c_1+c_2=0$，故可消去 $c_2=-c_1$；第一条填盘关系消去 $h=-3c_1$。第二条变成 $-3c_1-3c_1=0$，即 $6c_1=0$。这些是整数代换，不会添入新的关系。于是
$$
H_1(M;\mathbb Z)=\mathbb Z^2\oplus\mathbb Z/6,\qquad
[h]=-3[c_1],
$$
其中 $[h]$ 恰为二阶元。确实 $\varepsilon=2/3$，余核阶为 $3\cdot3\cdot(2/3)=6$，而 $L|\varepsilon|=3\cdot(2/3)=2$。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 用第一条填盘关系代去 $h=-2c_1$。改记 $x=c_2-c_1,\ y=c_3+c_1,\ z=c_4+c_1$，这是对剩下的四个生成元作整系数可逆换基。其余三个填盘关系成为 $2x=2y=2z=0$，总边界关系成为 $x+y+z=0$。消去 $z=-x-y$ 后，$2z=0$ 已由前两条推出，故
$$
H_1(M;\mathbb Z)\cong
\mathbb Z[c_1]\oplus(\mathbb Z/2)[x]\oplus(\mathbb Z/2)[y].
$$
$[h]=-2[c_1]$ 有无限阶。虽然 $\varepsilon=1/2+1/2-1/2-1/2=0$，每个填盘模型的重数却为 $2$，由命题 7.2 后的局部阻碍，没有截面。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 环带的两条剪口都按被剪的盘定向，因此穿过环带把 $c_1$ 送成 $-c_2$，把 $h$ 送成 $h$。环带乘圆只有产品领圈的作用，所以可将两个实心环面直接按这条配对粘合。第一块的子午线为 $3c_1+h$；送到第二块后成为 $-3c_2+h$。用第二块的第一组解，
$$
c_2=-\mu_2-2\lambda_2,\qquad h=3\mu_2+5\lambda_2,
$$
故子午线送成 $6\mu_2+11\lambda_2$。第一个系数是在第二章记号中的 $q$，第二个是 $p$，得 $M(11,6)$。这里两块的边界基换矩阵都是行列式 $1$，中间的环带换向在 $(c,h)$ 坐标中是 $\operatorname{diag}(-1,1)$，所以总体配对恰有行列式 $-1$。

若第二块改用 $(-3,8)$，则 $c_2=-3\mu_2-2\lambda_2$、$h=8\mu_2+5\lambda_2$，送来的子午线是 $17\mu_2+11\lambda_2$。第二章的重参数化将 $q$ 增加 $p$ 而不变同胚型；这里 $17=6+11$，它正是本章 (7.4) 中同时把 $w$ 乘以 $u$ 的选择变化。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解。** 由双线性，$d\,\ell_M(x,y)=\ell_M(dx,y)=0$，所以每个值属于 $\frac1d\mathbb Z/\mathbb Z$，其化简后的分母整除 $d$。另一方面，定理 8.2 的同构把 $x$ 送到阶同为 $d$ 的特征 $\chi$。$\chi$ 的像是有限循环群 $\frac1d\mathbb Z/\mathbb Z$ 的子群；若它的阶为某个 $e<d$，则 $e\chi=0$，与特征的阶为 $d$ 矛盾。故像的阶恰为 $d$，取像中生成元的一个原像 $y$，即得 $\ell_M(x,y)$ 的阶为 $d$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解。** 一个生成元的自配对为 $a/5$ 后，由双线性所有配对值均已确定；特征映射的分子相当于乘 $a\bmod5$，所以非奇异恰在 $a\in\{1,2,3,4\}$。变换生成元为 $k$ 倍只会乘 $k^2$；非零平方是 $1,4$，故两类是 $\{1,4\}$ 与 $\{2,3\}$。反定向令 $a\mapsto -a$，而 $-1=4$ 在这里是平方，故不会改变任一类。这只说明链环配对在这个群上不能单独识别定向反转，不等于存在反定向同胚。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解。** 识别 $\{0,1/2\}\subset\mathbb Q/\mathbb Z$ 为 $\mathbb F_2$ 加法群后，两个配对分别由互换矩阵与单位矩阵表示，两者行列式都在 $\mathbb F_2$ 上非零，故非奇异。第一种的任意向量 $(a,b)$ 自配对为 $(ab+ba)/2=ab\bmod\mathbb Z=0$；第二种的 $(1,0)$ 自配对为 $1/2$。是否所有向量自配对为零在等价下不变，故两者不等价。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解。** 连通和的群是 $\mathbb Z/2\oplus\mathbb Z/3$。两个生成元 $a,b$ 的和有阶 $\operatorname{lcm}(2,3)=6$，恰等于整个群的阶，故它生成循环群。正交直和使交叉配对为零，所以
$$
\ell(a+b,a+b)=\ell(a,a)+\ell(b,b)=\frac12+\frac13=\frac56\pmod{\mathbb Z}.
$$
其分母为 $6$，也符合该生成元的阶。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解。** 因 $H_0(M)$ 自由，一次上同调均由一阶同调到系数群的同态给出。因此 $H^1(M;\mathbb Q)\cong\mathbb Q$，$H^1(M;\mathbb Q/\mathbb Z)\cong\mathbb Q/\mathbb Z\oplus\mathbb Z/3$；后一个有限分量写成取值于 $\{0,1/3,2/3\}$ 的特征。系数商映射让有理数模整数，且必在挠子群上为零，因此其像是整个第一分量、第二分量零。这个像就是 Bockstein 的核；其像是挠 $H^2(M;\mathbb Z)$，由 Poincaré 对偶同构于 $\mathbb Z/3$。对自由方向的任意特征都可先有理提升，故被 Bockstein 消掉，留下的才是挠配对所用的特征。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解。** 若新绝对基的第 $j$ 个向量是旧基列向量 $U$ 的第 $j$ 列，双线性交矩阵变为 $Q'=U^{\mathsf T}QU$。相对坐标记录「与每个绝对基向量的配对」，所以同一个相对类的新坐标为 $u'=U^{\mathsf T}u$，另一类同理 $v'=U^{\mathsf T}v$。因此
$$
(u')^{\mathsf T}(Q')^{-1}v'
=u^{\mathsf T}U\,(U^{-1}Q^{-1}U^{-\mathsf T})\,U^{\mathsf T}v
=u^{\mathsf T}Q^{-1}v.
$$
给 $Q$ 加块 $[1]$ 或 $[-1]$ 时，新分量的整数余核为零，故新旧商群自然相同。逆矩阵分块，新增坐标在模整数配对中的贡献也是整数，故配对同构类型不变。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解。** 由例题 9.3，纤维圈为 $\mathbb Z/7$ 的生成元，其自配对为 $-1/(-7)=1/7$ 模整数。若反转四维流形取向，绝对交数变号，故用相同绝对基重建对偶基后矩阵变为 $[7]$，而边界的向外定向也反转。对偶的相对生成元可以随取向改变而变号，自配对不受生成元变号影响。按式 (9.3) 自配对变为 $-1/7$，恰是第八章的反定向规则。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解。** 余核有关系 $2u_1+u_2=0$ 与 $u_1+4u_2=0$，消去 $u_2$ 得 $7u_1=0$，故是 $\mathbb Z/7$ 且以 $u_1$ 生成。$\det Q=7$，$Q^{-1}=\frac17\begin{pmatrix}4&-1\\-1&2\end{pmatrix}$，所以 $\ell(u_1,u_1)=-4/7$ 模整数。反定向自同胚若存在，会将生成元变成 $ku_1$ 并使配对变号；由于 $4$ 与 $7$ 互素，这要求 $k^2\equiv-1\bmod7$。模 $7$ 的非零平方为 $1,2,4$，不含 $6$，故不存在这样的自同胚。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解。** $Q\mathbb Z^2=m\mathbb Z^2$，故边界群为 $(\mathbb Z/m)^2$。逆矩阵是 $\frac1m\begin{pmatrix}0&1\\1&0\end{pmatrix}$，配对取其负的模整数值，即 $((a,b),(c,d))\mapsto-(ad+bc)/m$。当 $m=2$ 时每个向量的自配对为 $-ab$，在模整数后都为零。对 $Q'=\operatorname{diag}(2,2)$，群同样为 $(\mathbb Z/2)^2$，但第一个生成元自配对为 $-1/2\ne0$，所以两份配对不等价。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解。** $W$ 缩到 $S^2\times\{0\}$，该零截面的法丛平凡、自交为零，故 $Q=[0]$。边界为 $S^2\times S^1$，其一阶同调为 $\mathbb Z$；也正等于零矩阵的余核。此时不存在 $Q^{-1}$，且边界的一阶同调不是全挠群。举例说，自由生成元的任意正倍数仍非零，不能为它取式 (8.1) 的整数填充链；本例挠子群为零，挠配对当然平凡。由此可见，长正合列给出的余核表示不需要 $\det Q\ne0$，但从整个余核直接使用逆矩阵则需要这一条件。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** 从 $S^1$ 上切开一点得到一段闭区间，所以 $P\cong S^2\times[0,1]$；它连通且退缩到 $S^2$，其基本群与一阶同调都平凡。由 (10.2)，回粘所得的基本群和一阶同调均为 $\mathbb Z$。乘积公式也给 $\pi_1(S^2\times S^1)\cong0\times\mathbb Z$，取交换化与前一结论相同。选 $a\in S^2$，以圆的正向走 $\{a\}\times S^1$。它穿过所选纤维球恰一次；给纤维以乘积中的定向，此交点为正，故交数为 $1$。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** 每份 $S^2\times S^1$ 的基本群为 $\mathbb Z$，一阶、二阶同调亦各为 $\mathbb Z$，例如由两因子的乘积胞腔结构直接算出。对任意给定的迭代次序，反复用 (10.1) 得 $\pi_1\cong\mathbb Z*\cdots*\mathbb Z=F_k$，且 $H_1,H_2$ 都为 $\mathbb Z^k$。回粘的三流形仍然连通，所以只有一个零次分支类；它闭且每块的定向沿反转边界方向的粘接相容，故也只有一个顶维基本类，$H_0,H_3$ 均为 $\mathbb Z$。把零次或顶次硬按直和计算会忽视接缝在 Mayer–Vietoris 的端部贡献。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** 该分割球的两侧恰是两个挖球透镜空间。挖球不改变基本群，所以两块的基本群分别为 $\mathbb Z/p,\mathbb Z/r$，都非平凡。若分割球是某嵌入球的边界，这个球内部必须等于补集的一个分支：内部在那一分支开，且因闭球紧、边界恰为分割球，在分支内亦闭。相应一侧就应是三球，基本群应平凡，矛盾。若 $p,r$ 互素，$H_1=\mathbb Z/p\oplus\mathbb Z/r\cong\mathbb Z/(pr)$，这与某个基本群为 $\mathbb Z/(pr)$ 的透镜空间的一阶同调相同，故一阶同调不足以区分。基本群可以区分：本例是两个非平凡循环群的自由积，交替词给无限阶元素，而透镜空间基本群有限。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** 从连通块 $P$ 开始，每一对边界球面用一个圆柱回粘。每次仍给一份连通空间，且其余边界球面不妨碍本次的相对胞腔计算。一个新一胞腔给一个自由的 $\mathbb Z$ 因子，一个新三胞腔不加基本群关系，故 $k$ 次后得 $\pi_1(P)*\mathbb Z*\cdots*\mathbb Z\cong\pi_1(P)*F_k$。每个新增生成元可取穿一条领圈并在连通旧块内返回的回路，选择不唯一。取交换化给 $H_1(M)\cong H_1(P)\oplus\mathbb Z^k$。这里需要整个切开块连通；若最初有若干块，一次回粘可能只是连接两块，并不会凭空多出一条回绕环。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** 命题 10.4 表明任何不分离球面都会给一个具有交数 $1$ 的非零二阶同调类。因此 $H_2(M)=0$ 时，每张嵌入球面都分离。但分离不等于某一侧是三球。取两个有限非平凡基本群的透镜空间，它们各自 $H_2=0$（由第二章，或由定向对偶与 $H^1=0$）。连通和由 (10.1) 仍有 $H_2=0$；其分割球两侧基本群均非平凡，所以由上一题的论证不围住三球。这个流形不是不可约的。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** 记两无限循环因子的生成元为 $u,v$，则公共生成元在左读成 $u^2$，在右读成 $v^3$，群为 $\langle u,v\mid u^2=v^3\rangle$。由定理 11.1，两因子都嵌入，故 $u,v$ 都无限阶；公共子群是由 $u^2=v^3$ 生成的一份无限循环群。因为 $u\notin\langle u^2\rangle$、$v\notin\langle v^3\rangle$，字 $uv$ 的约化过程含两个非单位陪集代表。任一单因子元素的正规形最多含一个代表且可能只有公共尾项，所以 $uv$ 不在任何一边的子群内。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** 让 $a$ 作用为 $x\mapsto-x$，$b$ 作用为 $x\mapsto2-x$，它们均为二阶反射。自由积的泛性质给从 $\mathbb Z/2*\mathbb Z/2$ 到直线等距群的同态。按函数复合先用右边，$ab$ 作用为 $x\mapsto x-2$，它的 $n$ 次作用为 $x\mapsto x-2n$，任何正次都不是恒等，故 $ab$ 在原群内也无限阶。两条二阶关系只是 $a^2=b^2=1$；并无 $ab=ba$ 的关系，因此不能把 $(ab)^2$ 写成 $a^2b^2$。这份由两个反射生成的像已经展示了差别。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** $T^2\times[0,1]$ 只给实心环面增添一个外领圈，粘后仍同胚于实心环面。也可按 van Kampen 直接看群：柱体一端的环面包含给 $\mathbb Z^2$ 上的同构，粘上实心环面则在该 $\mathbb Z^2$ 中杀死第一坐标圈、保留第二坐标圈为核心生成元。因此全群是 $\mathbb Z$。剩下一端经柱体识别到同一 $\mathbb Z^2$，其包含给 $(a,b)\mapsto b$（若另选核心正向，可差一个负号），核为 $\mathbb Z(1,0)$。命题 11.2 要求接缝的基本群在两侧都单射，但实心环面使非平凡子午线收缩，恰好违背这项条件。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** 任一纤维记号在原边界上都是 $\mathbb Z^2$ 的非零生成方向，而边界入两块基本群各自单射；粘后仍由命题 11.2 单射，所以两侧纤维回路都不是零伦。取交换化时，交换粘法的关系给 $[f_g]=[s_h]$、$[f_h]=[s_g]$；两边曲面边界都是交换子之积，故其一阶同调类为零。因此两个纤维的一阶同调类都为零，而作为基本群的公共子群仍有秩 $2$。接缝的一阶同调两个坐标可用 $s_g,f_g$ 表示，二者在 $M$ 中均为零，所以接缝 $H_1$ 的像秩是 $0$，与接缝基本群的像不同。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** 在两块交换化里，$s_g,s_h$ 已经消失，故两列粘接关系化为 $0=c[f_h]$ 和 $[f_g]=d[f_h]$。消去 $[f_g]$ 后没有别的关系作用于两个曲面的 $2g+2h$ 个自由方向。因此
$$
H_1(M;\mathbb Z)\cong\mathbb Z^{2g+2h}\oplus \bigl(\mathbb Z/c\mathbb Z\bigr),
$$
约定 $c=0$ 时右端循环项是 $\mathbb Z$。所以 $c=0$ 多一个自由方向，$|c|=1$ 时该项平凡，$|c|>1$ 时给一个阶 $|c|$ 的挠因子。取矩阵 $\begin{pmatrix}1&0\\3&-1\end{pmatrix}$，行列式为 $-1$，由标准角坐标上的线性变换实现为反定向环面映射；它有 $c=3$，给所求三阶挠类。该挠类不改变命题 11.2 对基本群接缝单射的判断。

</div>


## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

记纤维基为 $e_1,e_2$、圆周生成元为 $s$。$s$ 共轭 $e_1$ 得 $2e_1+e_2$，共轭 $e_2$ 得 $e_1+e_2$。由于 $\mathbb Z$ 交换，任意 $\chi$ 满足 $\chi(e_2)=\chi(e_1)+\chi(e_2)$，故 $\chi(e_1)=0$。再由 $\chi(e_1)=2\chi(e_1)+\chi(e_2)$ 得 $\chi(e_2)=0$。于是 $\chi((v,m))=m\chi(s)$，正是所求的整数倍。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

两个迹分别为 $3,1$；因此 $\det(A-I)=-1,\ \det(B-I)=1$。两个差矩阵皆在整数上可逆，(5.7) 给两个空间的 $H_1,H_2,H_3$ 都为 $\mathbb Z$，连通性给 $H_0=\mathbb Z$，高次为零。但若同胚，定理 12.2 要求 $A$ 共轭于 $B$ 或 $B^{-1}$。二阶行列式一矩阵有 $\operatorname{tr}B^{-1}=\operatorname{tr}B=1$，不能等于 $\operatorname{tr}A=3$，所以不同胚。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

取 $e=(1,-1)^{\mathsf T},u=(0,1)^{\mathsf T}$，列为这两向量的矩阵行列式是一，故为整数基。直接算得 $Ae=e$、$Au=(3,-2)^{\mathsf T}=u+3e$，于是新矩阵为 $U_3$。由 (5.7)，$(U_3-I)$ 的像是第一坐标群的三倍，故 $H_1(T_A)=\mathbb Z^2\oplus\mathbb Z/3$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

直接相乘给
$$
JAJ^{-1}=\begin{pmatrix}1&-1\\-1&2\end{pmatrix}=A^{-1}.
$$
于是 $F(v,t)=(Jv,-t)$ 在无限循环覆盖上满足 $Fd_A=d_A^{-1}F$，按定理 12.2 下降为所求自同胚。其局部行列式符号是 $\det J\cdot(-1)=-1$；覆盖粘合本身保持三维取向，所以这个负号也就是商流形上的取向号。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

特征值可写成 $\sigma\lambda,\sigma\lambda^{-1}$，其中 $\lambda>1$、$\sigma=\pm1$。于是
$$
|\operatorname{tr}A^m|=\lambda^m+\lambda^{-m}>\lambda+\lambda^{-1}=|\operatorname{tr}A|.
$$
不等号来自 $x+x^{-1}$ 在 $x>1$ 严格增加。与 $A$ 共轭或与 $A^{-1}$ 共轭的矩阵，迹都和 $A$ 相同，因此 $A^m$ 不满足定理 12.2 的判据，两个空间不同胚。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

当迹为 $-1$ 时，$A^2+A+I=0$ 给 $A^3=I$，且 $A\ne I$，故恰为三阶。迹零时 $A^2=-I$，故恰为四阶。迹一时 $A^2-A+I=0$ 给 $A^3=-I$，所以阶只能是二或六；二阶且 $A^3=-I$ 将迫使 $A=-I$，与迹一矛盾。故恰为六阶。分别取 $3,4,6$ 层底圆覆盖，就是首次使 $A^m=I$，对应三维环面。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

由 $A^3=-I$，六项中后二组三项分别与前三项相同。直接计算
$$
A^{\mathsf T}A=\begin{pmatrix}1&1\\1&2\end{pmatrix},\qquad
(A^2)^{\mathsf T}A^2=\begin{pmatrix}2&1\\1&1\end{pmatrix}.
$$
因此 $H=2(I+A^{\mathsf T}A+(A^2)^{\mathsf T}A^2)
=\begin{pmatrix}8&4\\4&8\end{pmatrix}$。再乘矩阵即可得 $A^{\mathsf T}HA=H$，而 $A^{\mathsf T}IA\ne I$。例如两个标准坐标向量关于 $H$ 的内积是四，不再正交；度量已按单值变换改了角度。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

此时覆盖生成元是 $(x,y,t)\mapsto(-x+3y,-y,t+1)$。故
$$
\mathrm dx+3t\,\mathrm dy\mapsto
-\mathrm dx+3\mathrm dy-3(t+1)\mathrm dy=-(\mathrm dx+3t\,\mathrm dy),\qquad
\mathrm dy\mapsto-\mathrm dy,\quad \mathrm dt\mapsto\mathrm dt
$$
（箭头表示拉回）。二层覆盖对应 $A^2=U_6$，覆盖变换平方是 $(x-6y,y,t+2)$。取 $s=t/2$，共标架第一项改写为 $\mathrm dx+6s\,\mathrm dy$，其在 $(x,y,s)\mapsto(x-6y,y,s+1)$ 下保持原符号。拉回的度量底部是 $4\,\mathrm ds^2$，这是原覆盖底圆长度加倍留下的系数，不影响正号剪切的检验。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

记 $E_1=e^{-at}\partial_x,E_2=e^{at}\partial_y,E_3=\partial_t$。有 $[E_3,E_1]=-aE_1,\ [E_3,E_2]=aE_2,\ [E_1,E_2]=0$。正交标架内积为常数，Koszul 公式化为
$$
2\langle\nabla_XY,Z\rangle
=\langle[X,Y],Z\rangle-\langle[Y,Z],X\rangle+\langle[Z,X],Y\rangle
$$
（$X,Y,Z$ 取标架向量）。由这些括号得唯一非零的连接项
$$
\nabla_{E_1}E_1=-aE_3,\quad \nabla_{E_1}E_3=aE_1,\quad
\nabla_{E_2}E_2=aE_3,\quad \nabla_{E_2}E_3=-aE_2.
$$
采用 $R(X,Y)Z=\nabla_X\nabla_YZ-\nabla_Y\nabla_XZ-\nabla_{[X,Y]}Z$，有 $R(E_1,E_2)E_2=a^2E_1$。另有 $R(E_1,E_3)E_3=-\nabla_{aE_1}E_3=-a^2E_1$ 与 $R(E_2,E_3)E_3=-\nabla_{-aE_2}E_3=-a^2E_2$，所以三个截面曲率分别是 $a^2,-a^2,-a^2$。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

由 (5.7)，因 $A^m$ 仍没有特征值一，有限挠群的阶为
$$
|\det(A^m-I)|=|2-\operatorname{tr}A^m|
 =\big|2-\sigma^m(\lambda^m+\lambda^{-m})\big|.
$$
将最后一式除以 $\lambda^m$，得 $\big|2\lambda^{-m}-\sigma^m(1+\lambda^{-2m})\big|\to1$，所以挠群阶与 $\lambda^m$ 渐近等价。取对数再除以 $m$，极限就是 $\log\lambda$。

</div>

## 第十四章

[返回本章习题](14_open_books_and_relative_monodromy.md#习题)

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 固定角度 $e^{2\pi it}$，给定 $|z|<1$ 后，$w=e^{2\pi it}\sqrt{1-|z|^2}$ 唯一确定，所以去掉书脊的一页是参数为 $z$ 的开圆盘，闭包到 $|z|=1$ 时落在 $w=0$，仍为拓扑闭圆盘。用 $z$ 作全圈的页内坐标，$t$ 增加一周后 $z$ 原样返回，回位恒等。更具体地，固定 $0<\varepsilon<1$ 后，$|w|\ge\varepsilon$ 的部分由 $|z|\le\sqrt{1-\varepsilon^2}$ 与 $\arg w$ 给出圆盘乘圆周；$|w|\le\varepsilon$ 的部分以 $(z/|z|,w)$ 为坐标，是书脊乘小圆盘。在接缝上固定 $z/|z|$ 并改变 $\arg w$ 就是小圆盘的子午线，粘合与第 14.1 节相同。闭页的光滑边界坐标也可用书脊侧的径向变量 $|w|$，不必让上式中的 $z$ 坐标延伸作光滑边界参数。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** 对 $g=1,b=2$，$\Sigma$ 可由一盘加 $2g+b-1=3$ 条带组成，故收缩到三个圆的楔和，一次同调是 $\mathbb Z^3$。恒等回位使 $\Delta_\varphi=0$，所以 $H_1(M)=\mathbb Z^3$。定理 14.3 给属为 $3$ 的 Heegaard 曲面。任何属为 $h$ 的 Heegaard 同调呈示（第 4 章）都以 $h$ 个生成元表示一阶同调，故其自由秩不能超过 $h$；本例强制 $h\ge3$，因此该分解恰为最小属。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 由于两弧的有向端点完全相同，$\alpha'_j-\alpha_j$ 是绝对一周期。两条回位差的差为
$$
(\varphi_*-\mathrm{id})[\alpha'_j-\alpha_j]\in H_1(\Sigma).
$$
因此它们在已经除去绝对闭路差的群中一致。若 $b=1$，对的正合列只说明每个相对类可从绝对类得到；这时相对回位差的像正是绝对回位差的像，并不保证后者为零。例如例 14.2 的剪切回位就留下一个非零闭路关系。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** 只有一个边界分支，故由定理 14.1 可直接用绝对回位差的列关系。第一列是 $(A-I)u=v$，于是 $v$ 消失；第二列是 $(A-I)v=2u+2v$，用第一条消去 $v$ 后只留下 $2u=0$。所以 $H_1(M)=\mathbb Z/2$，$u$ 的像生成它、非零。$M(2,1)$ 也有这个一次同调群，但仅从一次同调的呈示不能得出三维流形同胚，更不能由此断言当前开书的双页分解可降为属一。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 设 $\varphi_s$ 从 $\varphi_0=\varphi$ 同位到 $\varphi_1=\psi$。令 $h_t=\psi^{-1}\circ\varphi_{1-t}$，则 $h_0=\mathrm{id}$、$h_1=\psi^{-1}\varphi$。把 $N_\varphi$ 的 $[x,t]$ 送到 $N_\psi$ 的 $[h_t(x),t]$；在 $t=1$ 处，目标用 $\psi$ 识别 $[h_1(x),1]=[\psi h_1(x),0]=[\varphi(x),0]$，与先在源中换代表再映射的结果相同。逆由 $h_t^{-1}$ 在每个时刻给出，也在接缝相容。因为 $h_t$ 在固定边界领圈恒等，实心环面填充用恒等映射就能相接。这样得所求保角度同胚；若同位光滑且在端点附近按时间重参数化为常值，则这一构造也可给出微分同胚。

</div>

## 第十五章

[返回本章习题](15_annular_open_books_and_twist_variation.md#习题)

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 以中间环面的 $m=y$、$\ell=x$ 方向为基，$r=0$ 端填 $m$，$r=1$ 端固定 $\theta$ 的时间圈映成 $m-3\ell$。为使定义 2.4 的 $p$ 非负，采用同一无向斜率的相反代表 $-m+3\ell$，故 $(p,q)=(3,-1)$：负号是翻转整条斜率定向时出现的，不是从群阶猜的。按定理 2.5，$\pi_1=\mathbb Z/3$，一次同调也是 $\mathbb Z/3$；零次与三次同调为 $\mathbb Z$，二次及更高于三次的同调为零。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 若函数为 $\chi_0,\chi_1$，则 $(1-s)\chi_0+s\chi_1$ 对 $s\in[0,1]$ 仍光滑，并在一个共同的边界领圈分别恒等于零和一。代入 (15.1) 得到固定边界领圈的回位同位，练习 14.5 的同胚保持开书角度。对反射 $R(\theta,r)=(-\theta,r)$ 有
$$
R\tau_kR^{-1}(\theta,r)=(\theta-k\chi(r),r)=\tau_{-k}(\theta,r).
$$
在映射环面取 $[\theta,r,t]\mapsto[R(\theta,r),t]$；接缝相容正由这条共轭等式给出。在填充上用 $(z,d)\mapsto(Rz,d)$ 延拓。该映射反转页面方向而保持绕行角度，故反转整体定向；因此这里只宣称同一无定向同胚型。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 从 $\operatorname{Int}(u,v)=1$ 与 (15.5) 得 $\varphi_*u=u+2v$、$\varphi_*v=v$，于是 $\Delta_\varphi(u)=2v$、$\Delta_\varphi(v)=0$。再扭 $u$ 时，相交数应在旧回位之后读：$\operatorname{Int}(u+2v,u)=-2$，$\operatorname{Int}(v,u)=-1$。由 (15.6)，新的两个差为
$$
\Delta_{\tau_u\circ\varphi}(u)=2v-2u,\qquad
\Delta_{\tau_u\circ\varphi}(v)=-u.
$$
所以商群先杀掉 $u$，再留下 $2v=0$，即 $\mathbb Z/2$，生成元由 $v$ 表示。若在公式中把第一项的相交数误算为 $\operatorname{Int}(u,u)=0$，虽然本题经消元偶然仍得到同一抽象群，原来的回位差却已写错。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 曲线 $C$ 与 $C_0$ 夹出环形领圈。绝对闭路从领圈进入或离开必须成对发生，带符号的跨越次数相抵，故它与 $C$ 的代数相交数为零。由 (15.5)，扭转在绝对同调上恒等。对从 $C_0$ 出发到 $C_1$ 的弧只有一次横向相交，故回位差是 $\pm k[C]$。有边界的连通有向曲面的 $H_1$ 是自由阿贝尔群，因而 $k\ne0$、$[C]\ne0$ 时不为零。如果只有一个边界分支，就没有这样的跨边界弧；并且该边界圈本身是整张定向曲面的边界，$[C]=0$。所以多边界不仅在画图上方便，还制止了这两项消退。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 在页 $A$ 内，按 $\theta$ 增加取向的两条边界圈都是芯圆的同调类 $u$；可把其中一条沿 $r$ 连续平移到另一条。闭页的边界附加领圈只把该类推到相应书脊，不改变其像。所以两条书脊均表示 (15.2) 中 $u$ 的像。$k=0$ 时阶为无限，$k=1$ 时该元素为零、阶为 $1$，$k=4$ 时阶为 $4$。若改用页面诱导的边界定向，两个边界的方向相反；于是它们的类互为负元而非同取 $u$。两条定向边界的和作为整张页的边界在闭三维流形中为零，正好与这个符号规则吻合。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** $Q_{01\mid23}$ 避开棱 $01$ 和 $23$，穿过 $02,03,12,13$。在 $012$ 面的分割为 $\{0,1\}\mid\{2\}$，弧切角 $2$；在 $013$ 面切角 $3$；在 $023$ 面切角 $0$；在 $123$ 面切角 $1$。$T_0$ 穿过 $01,02,03$，在 $012,013,023$ 三张面各有一条切角 $0$ 的弧，在 $123$ 面没有弧。四边形对每一张面都有一条弧，但被切出的顶点随面变，不能给四边形只贴一个固定的切角标号。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 第一侧的四边形分割 $02\mid13$ 在 $012$ 面留下切角 $1$ 的弧，故该侧三类总弧数为 $(2,1+2,0)=(2,3,0)$。第二侧的四边形分割 $04\mid12$ 留下一条切角 $0$ 的弧，因此它的三角片计数必须为 $(1,3,0)$，方能恢复 $(2,3,0)$。$T_4$ 在不含顶点 $4$ 的面 $012$ 上没有边界弧，从这张面不能读出其计数；它仍会受其他公共面的方程约束。只检查总弧数五条不会保证这三项逐类型一致。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 可取三片为 $\lambda_0=4/5,\lambda_0=9/10,\lambda_2=5/6$，两张四边形为 $\lambda_0+\lambda_1=2/5,3/5$。两张 $T_0$ 在不同平面上；它们与 $T_2$ 无交，因为 $\lambda_0+\lambda_2$ 若同时取这些值将大于一。前两片上 $\lambda_0+\lambda_1\ge4/5$，$T_2$ 上 $\lambda_0+\lambda_1\le1/6$，所以三角片都避开两个四边形平面，两张四边形也彼此平行不交。若加 $Q_{02\mid13}$，它必须同时穿过 $01$ 和 $23$，这两条棱恰在任一张 $Q_{01\mid23}$ 的不同侧。新圆片连通，因而必穿过已有四边形，不是调整平面参数就能避免的现象。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** $01$ 与 $02$ 边各有三个端点，$12$ 边有两个。靠 $0$ 的两条弧分别连 $(01,1)$ 到 $(02,1)$、$(01,2)$ 到 $(02,2)$。靠 $1$ 的一条连 $(01,3)$ 到 $(12,1)$；靠 $2$ 的一条连 $(02,3)$ 到 $(12,2)$。若把靠 $0$ 的配对交叉改为 $1$ 接 $2$ 和 $2$ 接 $1$，这两对端点沿三角形一周就会交替出现。第一条弧分开三角形后，第二条的两个端点落在不同侧，任何连接都必穿过第一条。这解释了两张面只要类型计数一致，就能把实际端点配对也一致地安排好。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 若公共面含 $v$，两侧四面体都含 $v$，各贡献一条切角 $v$ 的弧；若面不含 $v$，两侧这类三角片均不在该面留弧。故匹配。取一个固定 $c\in(3/4,1)$，在每个含 $v$ 的四面体中让三角片是 $\lambda_v=c$。从 $v$ 出发穿过这片的射线继续延伸到对面 $\lambda_v=0$，给三角片与对面三角形的等价；在公共面上这些径向映射一致。所有对面三角形正是 $v$ 的链环，所以这张曲面同胚于该链环，即一个小球面。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** 四维单纯形有五个顶点，边界的五张四面体各遗漏一个顶点。固定 $v$ 后，四个邻接四面体各有一张 $T_v$，所以 $T=4,Q=0$。从 $v$ 发出的四条棱各穿一次，其他棱不穿，故 $\sum_e n_e=4$；由（17.1）得 $4-4/2=2$。另外每条棱邻三个四面体：除棱的两个端点外，还需从余下三个顶点选两点。每张三角片在（17.2）贡献 $1-3/2+3/3=1/2$，四片相加仍为 $2$。曲面有 $6$ 条边、$4$ 张面和 $4$ 个顶点，与一个四面体球面吻合。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 五个四面体按遗漏顶点分类：遗漏 $0$ 或 $1$ 时，剩下一只标为 $1$ 的顶点，等值片是三角形，共两片；遗漏 $2,3,4$ 时，两种标值各剩两点，得到三张四边形。曲面穿过的棱是从标值一的一侧到标值零的一侧，恰 $2\cdot3=6$ 条，各穿过一次。因此 $\chi=6-2/2-3=2$。在完整四维单纯形里，等值方程是 $\lambda_0+\lambda_1=1/2$，其余三个坐标和也为 $1/2$，每项非负。这片三维截面是缩放后的线段与三角形的积，即三角柱；只有坐标至少一个为零的部分落在原单纯形边界，这恰是三角柱的表面。因此所得曲面是一个球面，不仅是总示性数为二的某种可能不连通的组合。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 新旧向量都来自同一剖分上的仿射水平集，因此分别满足匹配方程，它们的和也满足 $A(x+y)=Ax+Ay=0$，且所有坐标仍非负。但四面体 $0123$ 在旧标值下被按 $01\mid23$ 分成两对，在新标值下被按 $02\mid13$ 分成两对。因此在此块两种四边形的坐标各为一。两种四边形不能互不相交，故这个和不是一张嵌入正规曲面的坐标。这正是先固定一套四边形选择、再使用加法的原因。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 当 $x_3=0$，前两个坐标也都为零；$x_3=1$ 时恰有 $(2,0,1),(1,1,1),(0,2,1)$ 三种可能，均基本，因为任何两个非零解相加的第三坐标至少为二。若 $x_3\ge2$，则 $x_1+x_2\ge4$，至少一项不小于二。可从其对应方向扣去 $(2,0,1)$ 或 $(0,2,1)$，留下同样约束下第三坐标小一的非负解。归纳到 $x_3=1$ 就能用三种基本向量分解全部解，原 $x_3\ge2$ 的解也因此不基本。$2(1,1,1)=(2,0,1)+(0,2,1)$ 的两种分解使用的向量不同，说明生成不等于独立。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 每条被穿过的棱有 $d_e\ge6$。对三角片，（17.2）的系数至多 $1-3/2+3/6=0$；对四边形片，至多 $1-4/2+4/6=-1/3$。如果有至少一张四边形，整个和严格为负。若没有四边形，按例 17.1，其非零坐标是若干顶点链环球的和，示性数为一个正的偶数；但前面的三角片界又要求示性数不正，矛盾。所以满足题设的非空曲面一定有四边形，从而示性数严格为负。这里从未使用那些没被曲面碰到的剖分棱的度数。

</div>

## 第十八章

<div data-mb-solution="ch18-sol01" data-mb-for="ch18-ex01">

**解。** 对 $h=5,g=3$，式（18.1）给 $2|D|\le4$，即 $|D|\le2$。把属三曲面的第一条柄圈映为 $\mathbb Z/2$ 的非零元，得到连通二层覆盖；它的源属为 $1+2(3-1)=5$，用拉回定向得到度 $+2$，翻转源的定向（或先作一次源曲面的反定向自同胚）得到度 $-2$。若目标属四，式（18.1）为 $3|D|\le4$，因此度 $2$ 不可能。

</div>

<div data-mb-solution="ch18-sol02" data-mb-for="ch18-ex02">

**解。** 设 $m=|D|$，令 $k=1+m(g-1)$。由取值到 $\mathbb Z/m$ 的满射得到一个源属正好为 $k$ 的连通覆盖 $\Sigma_k\to\Sigma_g$，度 $m$。条件是 $h\ge k$。若 $h=k$，复合恒等映射即可；否则写 $\Sigma_h=\Sigma_k\#\Sigma_{h-k}$。在 $\Sigma_k$ 挖盘后的部分上令映射为恒等。在用于替代该盘的另一张带边界曲面上，把其边界按粘合所给的参数映到盘边界，在边界领口内用径向坐标收缩到盘心，剩余部分常值到盘心。这给连续映射 $\Sigma_h\to\Sigma_k$。目标中盘外一点只有一个原像，且局部定向保持，故该映射度为 $+1$。复合覆盖得度 $m$；若 $D<0$，先复合一次反定向自同胚（可用三维中标准柄状曲面模型的镜面反射），度就为 $-m$。

</div>

<div data-mb-solution="ch18-sol03" data-mb-for="ch18-ex03">

**解。** 这里 $g-1=2$，三个非零度分别要求属至少为 $1+2\cdot3=7$、$1+2\cdot2=5$、$1+2\cdot1=3$。所以
$$
\chi_-(S)\ge4(3+2+1)=24.
$$
只用总度 $3-2+1=2$ 则给 $\chi_-(S)\ge4\cdot2=8$。取来源分别为连通三层覆盖、反定向的连通二层覆盖、恒等一层覆盖，三个属下界同时取到，所以 $24$ 可达。

</div>

<div data-mb-solution="ch18-sol04" data-mb-for="ch18-ex04">

**解。** 三点同在竖直测地线上，三角形退化且面积为零；在三条边上都有 $dx=0$，边积分也直接给 $A=0$。加第四点 $s$ 后，四个面的带符号组合为 $A(q,r,s)-A(p,r,s)+A(p,q,s)-A(p,q,r)$。以边 $rs$ 为例，前两项都包含边积分 $\int_{r\to s}\eta$，系数分别为 $+1$ 与 $-1$。边 $pq$ 在后两项也如此；其余四边同理各出现两次而符号相反，故总和为零。不需要将斜边描述成某个半圆再积分。

</div>

<div data-mb-solution="ch18-sol05" data-mb-for="ch18-ex05">

**解。** 取两侧同属的辛基 $u_j,v_j$，约定 $u_i\smile v_j=\delta_{ij}\omega$，其余同类型积为零，反序杯积带负号。定义形式上的拉回在一次上把 $u_j$ 送到 $3u_j$、把 $v_j$ 送到 $v_j$，在二次上把定向类 $\omega$ 送到 $3\omega$，在零次上保持单位。它保杯积、在一次上有理可逆，并与形式上的度 $3$ 一致，故这项代数检查不能排除 $3$。真实曲面若同属 $g\ge2$，式（18.1）却给 $|D|\le1$，所以该代数映射不由真实曲面映射产生。

</div>

## 第十九章

<div data-mb-solution="ch19-sol01" data-mb-for="ch19-ex01">

**解。** $m=6$、$d=\gcd(6,4,0,0,0)=2$。从曲面闭路得到的层置换生成模六加 $4$（或减 $4$），轨道恰为奇偶两组，每组 $3$ 层。各分支属为 $1+3(2-1)=4$，总复杂度为 $2\cdot(2\cdot4-2)=12$，与式（19.3）一致。沿目标圆周正向一周在原来的六个标签上加 $1$，所以两支互换，虽然这个微分同胚在整个纤维上的阶为 $6$，而非 $2$。

</div>

<div data-mb-solution="ch19-sol02" data-mb-for="ch19-ex02">

**解。** 本原 $\alpha$ 有整周期生成整个 $\mathbb Z$，故层作用在模四上是传递的，只有一个分支。其属为 $1+4(3-1)=9$。共定向由 $dF$ 给定，而 $dF$ 的圆周方向导数是 $-4$，所以纤维投影的度为 $-4$ 而非 $+4$。沿目标圆周正向一周，回位是 $t\mapsto t-1/4$，它的四次幂是恒等，前三次没有恒等，故阶为 $4$。

</div>

<div data-mb-solution="ch19-sol03" data-mb-for="ch19-ex03">

**解。** 对 $\alpha=0$ 可取 $f=0$，于是 $F(x,t)=-3t$。零水平集是三张水平曲面，分别在 $t=0,1/3,2/3$；每张曲面因正法向取负圆周向，均取与 $\Sigma_g$ 相反的定向。复杂度总和为 $3(2g-2)$。由连通纤维丛提升基底闭路再在纤维内闭合的办法，任何实现它的连通纤维丛都要求对应的基本群同态满射到 $\mathbb Z$。但 $-3\,dt$ 的像只是 $3\mathbb Z$，故不可能。

</div>

<div data-mb-solution="ch19-sol04" data-mb-for="ch19-ex04">

**解。** 层零的 $a_1$ 从层零到层一，其余生成元作为一胞腔都留在同层。把 $[a_1,b_1]$ 的附着路径从层零开始正向提升：先走 $a_1$，再走层一的 $b_1$，沿反向的同一条 $a_1$ 回到层零，最后反走层零的 $b_1$。故边界链为 $(z-1)b_1$。其余交换子只在同层走，边链全部成对相消。因此 $\operatorname{im}\partial_2=(z-1)R\,b_1$。而 $\partial_1$ 只在 $a_1$ 的坐标非零，为乘 $z-1$；因 $R$ 整环，核由除 $a_1$ 外的所有生成元自由张成。于是
$$
H_1(\widetilde\Sigma_\alpha;\mathbb Q)
\cong R^{\,2g-2}\oplus R/(z-1).
$$
自由部分的秩来自剩下的 $2g-2$ 条柄圈；挠部分是 $R$ 模意义的挠，在有理向量空间里保留一维，不是整同调里的有限阶元素。

</div>

<div data-mb-solution="ch19-sol05" data-mb-for="ch19-ex05">

**解。** 所给总度为 $2$，但绝对值之和至少为 $4$，式（18.3）给 $\chi_-\ge4(2g-2)>x_M(\phi)=2(2g-2)$。一般说，若两步都取等，三角不等式取等要求所有非零投影度同号，号与总度一致；若总度为零，则所有分支的度都必须为零。前一步取等要求每一分支分别耗费恰好的 $\max\{-\chi(S_i),0\}=(2g-2)|D_i|$，因为各分支的差都非负。不计度的分支因而只能是球面或环面；非零度分支的属应为 $1+(g-1)|D_i|$。这是相对于度不等式取等的判断，并不声称任意这样的分支能嵌入实现指定同调类。

</div>
