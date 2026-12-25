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

<div data-mb-solution="ch10-ex06-answer" data-mb-for="ch10-ex06">

**解 10.6。** 给第 $j$ 张球面依次切开并封口，记第 $j$ 次操作后的闭流形为 $M_j$，其中 $M_0=M$。可选两两不交的领圈。第 $j$ 次切开后、还未封口的空间，可以从连通块 $P$ 得到。对先前已经处理的球面，接回两个封口球；对尚未处理的球面，接回原来的球面柱体；第 $j$ 张球面则保留两张边界。因此这份空间保持连通，第 $j$ 张球面在 $M_{j-1}$ 中不分离。命题 10.5 给 $M_{j-1}\cong M_j\#(S^2\times S^1)$。最后 $M_k=\widehat P$，于是得到所求迭代连通和。定理 10.1 进一步给 $b_1(M)=b_1(\widehat P)+k$。故 $k\le b_1(M)$，而等号恰当 $\widehat P$ 的第一 Betti 数为零。

</div>

<div data-mb-solution="ch10-ex07-answer" data-mb-for="ch10-ex07">

**解 10.7。** 由定理 10.1，
$$
H_1(N)\cong \mathbb Z/2\oplus\mathbb Z/3\cong\mathbb Z/6 .
$$
两份透镜空间由不可约的 $S^3$ 覆盖，故不可约而且是非平凡的素因子。定理 10.7 给出它们的唯一性。由定向 Poincaré 对偶和整数系数的一阶通用系数公式，有 $H_2(N)\cong H^1(N)\cong\operatorname{Hom}(H_1(N),\mathbb Z)=0$，所以命题 10.4 排除不分离球面。连通和自身的接缝是分离球面。它的两侧分别有非平凡基本群 $\mathbb Z/2$、$\mathbb Z/3$，所以都不是三球。而 $L(6,1)$ 一样有 $H_1\cong\mathbb Z/6$，也由 $S^3$ 覆盖，故不可约。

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

<div data-mb-solution="ch11-ex06-answer" data-mb-for="ch11-ex06">

**解 11.6。** 两个行列式分别为 $-1$ 和 $7-8=-1$。下左项都是 $c=4$，由练习 11.5 的计算，两份流形都有 $H_1\cong\mathbb Z^4\oplus\mathbb Z/4$。接缝可以用右边界基 $(s_+,f_+)$ 表示，$[s_+]=0$，而 $[f_+]$ 生成四阶直和项，所以两种情况下接缝同调的像均为 $\mathbb Z/4$。第一份矩阵的上右项 $b=0$，能拼合整份 Seifert 纤维化，JSJ 环面族为空。第二份有 $b=2$，按例题 11.5，只有切开接缝才把它分成两份 Seifert 块，故 JSJ 环面族由接缝组成。一阶同调相同，所以仅靠该不变量无法区分它们。由第三十二章，第一份基本群有正规无限循环纤维子群，第二份没有，因而两空间不可能同胚。

</div>

<div data-mb-solution="ch11-ex07-answer" data-mb-for="ch11-ex07">

**解 11.7。** 用 $x,y$ 作为 $\mathbb R/\mathbb Z$ 坐标。顶部 $(x,y,1)$ 与底部 $(x+ky,y,0)$ 相粘，所以
$$
[(x,y,t)]\longmapsto (y,t\bmod 1)
$$
定义了到 $T^2$ 的投影。固定右边两个坐标后，剩下的是 $x$ 的圆。沿底圆的普通短弧可用原乘积坐标给出局部平凡化，跨接缝时，纤维坐标的过渡是随 $y$ 变化的平移 $x\mapsto x+ky$，所以该投影确是圆丛。它给出全空间的 Seifert 结构。环面丛的万有覆盖仍是 $\mathbb R^3$，故全空间不可约，可以由定理 11.4 判定空 JSJ 环面族。若改看原来的投影到 $t\bmod1$，环面纤维在 $T^2\times\mathbb R$ 中是一份积纤维，包含诱导 $\pi_1$ 同构，再由覆盖投影在 $\pi_1$ 上单射，所以这张环面基本群不可压缩。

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


## 第二十章

[返回章末习题](20_framed_link_fillings_and_integral_linking_matrices.md#习题)

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解 20.1。** 整关系矩阵为 $Q=\operatorname{diag}(2,3,0)$，故三条子午元分别给 $\mathbb Z/2,\mathbb Z/3,\mathbb Z$，没有混合关系，于是
$$
H_1(M)\simeq \mathbb Z/2\oplus\mathbb Z/3\oplus\mathbb Z.
$$
保留最后一条自由生成元表明矩阵非满秩，$Q^{-1}$ 不存在。第八章的挠配对仍有定义，但本题不能把整个 $3\times3$ 关系矩阵硬套进逆矩阵公式，也不能由两两链环数都是零推出链环本身就是分离的。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解 20.2。** $Q=\begin{pmatrix}3&1\\1&-2\end{pmatrix}$。第一列关系给 $u_2=-3u_1$，代入第二条 $u_1-2u_2=0$ 得 $7u_1=0$。因 $|\det Q|=7$，$u_1$ 正是七阶生成元。矩阵求逆得
$$
-Q^{-1}=\frac17
\begin{pmatrix}-2&-1\\-1&3\end{pmatrix}.
$$
所以两个自配对依次为 $-2/7$、$3/7$。按倍数关系计算，$\ell(u_2,u_2)=9\ell(u_1,u_1)=-18/7\equiv3/7$；混合项也给 $-3(-2/7)=6/7\equiv-1/7$，两项均核对无误。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解 20.3。** 令 $\epsilon_i\in\{\pm1\}$ 记录是否反向，置 $E_\epsilon=\operatorname{diag}(\epsilon_1,\ldots,\epsilon_m)$。反向时与分支同向的 $\lambda_i$ 和须与分支正链环的 $\mu_i$ 均乘 $\epsilon_i$，所以整数斜率 $n_i\mu_i+\lambda_i$ 只整体乘 $\epsilon_i$，没有改变实际填充。链环数 $\ell_{ij}$ 乘 $\epsilon_i\epsilon_j$，对角 $n_i$ 不变。因此 $Q'=E_\epsilon Q E_\epsilon$，非奇异时 $-(Q')^{-1}=E_\epsilon(-Q^{-1})E_\epsilon$。同一个实际同调类从旧列 $u$ 换到新列 $E_\epsilon u$，另一列也同样换基；代入矩阵后四个符号矩阵两两抵消，故配对不变。即使 $Q$ 奇异，整关系商的换基同构也仍成立。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解 20.4。** $Q=\begin{pmatrix}4&2\\2&4\end{pmatrix}$。令 $x=u_1,\ y=u_2+2u_1$，这是整可逆换基。原关系 $4u_1+2u_2=0$、$2u_1+4u_2=0$ 变为 $2y=0$、$4y-6x=0$，等价于独立的 $6x=0$、$2y=0$。故为 $\mathbb Z/6\oplus\mathbb Z/2$，按不变因子升序为 $2,6$。原子午基中的配对矩阵为
$$
-Q^{-1}=\frac1{12}\begin{pmatrix}-4&2\\2&-4\end{pmatrix}.
$$
代入 $x=(1,0)^{\mathsf T}$、$y=(2,1)^{\mathsf T}$，得 $\ell(x,x)=-1/3$、$\ell(x,y)=-1/2$、$\ell(y,y)=-1\equiv0$，由对称性即得全部。直和表示的是群，配对在这组生成元中并非正交直和。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解 20.5。** 二次交矩阵为 $Q=\begin{pmatrix}1&1\\1&1\end{pmatrix}$，其像是由 $(1,1)^{\mathsf T}$ 张成的本原秩一子群，故 $H_1(M)\cong\mathbb Z$，可取 $u_1$ 为生成元。又 $H_1(W)=0$、$H_0(W)$ 自由，整系数普遍系数给 $H^1(W)=0$，由 Poincaré–Lefschetz 对偶得 $H_3(W,M)=0$。所以 $(W,M)$ 的长正合列给
$$
0\to H_2(M)\to H_2(W)\xrightarrow{Q}H_2(W,M).
$$
$H_2(M)$ 注入后恰是由 $(1,-1)^{\mathsf T}$ 张成的整数核，即两张有向二次基曲面之差对应的类来自边界。此处「核」说明边界的二次类来源，并不是一个可以用有理逆矩阵求配对的方向。

</div>

## 第二十一章

[返回章末习题](21_rational_link_surgery_and_meridian_linking_form.md#习题)

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解 21.1。** 一分支的整数关系都是 $7u=0$，故两群同为 $\mathbb Z/7$；有理矩阵分别是 $[7/3]$、$[7/2]$，所以指定子午元的自配对为 $-3/7$ 与 $-2/7$。若保定向同胚把第一个子午元送到第二个的 $a$ 倍，须有 $3\equiv2a^2\pmod7$。但 $3/2\equiv5\pmod7$，非零平方剩余只有 $1,2,4$，故排除保定向同胚。反定向时后一配对变号，条件是 $3\equiv-2a^2\pmod7$；此时 $-3/2\equiv2$ 是平方，故配对不再给阻碍。满足这一条件仅说明在配对层面相容，不能由此推出给定的两个填充确有反定向同胚。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解 21.2。** 取第 $i$ 条斜率给第 $i$ 列，有
$$
A=\begin{pmatrix}3/2&1\\1&2\end{pmatrix},\qquad
AD=\begin{pmatrix}3&1\\2&2\end{pmatrix}.
$$
第二条关系给 $u_1=-2u_2$，代入第一条给 $-4u_2=0$，且 $|\det(AD)|=4$，故 $u_2$ 是循环四阶生成元。$A$ 的行列式为 $2$，其逆的右下元为 $(3/2)/2=3/4$，所以 $\ell(u_2,u_2)=-3/4$。若把 $q_1=2$ 错乘到整矩阵的第一行，就不是从第一条斜率来的关系，不能用其结果替代这些子午坐标计算。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解 21.3。** 此时
$$
A=\begin{pmatrix}2&1\\1&1/2\end{pmatrix},\qquad
AD=\begin{pmatrix}2&2\\1&1\end{pmatrix}.
$$
两列同为 $(2,1)^{\mathsf T}$，等价于唯一关系 $u_2=-2u_1$，故 $H_1(M)\cong\mathbb Z$。$\det A=2\cdot(1/2)-1=0$，不存在 $A^{-1}$，不能套用 (21.2)；本题一次同调的挠子群本身为零。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解 21.4。** 形式上把 $(6,2)$ 当作一条整关系，会写出 $\mathbb Z/6$，且有理矩阵是 $[3]$，由逆矩阵猜出的形式为
$$
([u],[v])\longmapsto -uv/3\pmod{\mathbb Z}.
$$
它模 $6$ 虽然良定义（改变 $6$ 的倍数只加整数），但若取 $v=1$，便知左核恰是 $u$ 为 $3$ 的倍数，即 $\{[0],[3]\}$；它不是非奇异的挠链环配对。实际简单斜率必须是本原的，将 $(6,2)$ 约成 $(3,1)$ 后得整关系 $3u=0$、$H_1(M)=\mathbb Z/3$，子午元自配对仍是 $-1/3$，但在正确的循环群上已非奇异。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解 21.5。** 中间分支按子午填充等于把原先取走的管重新装回；因此其余填充发生在只删去第 $1,3$ 分支的外部，且 $u_2=0$。这时两个分支的两两链环数是 $0$，故
$$
A=\operatorname{diag}(5/2,-3/2),\qquad AD=\operatorname{diag}(5,-3).
$$
一次同调为 $\mathbb Z/5\oplus\mathbb Z/3$，子午基的配对是对角矩阵 $\operatorname{diag}(-2/5,\,2/3)\bmod\mathbb Z$。不用知道剩余两分支是否是分离链环，就可由链环数得到这些不变量。若保留了 $q_2=0$ 的那一列在整方程中，可直接用 $u_2=0$ 消元；但有理矩阵要写 $p_2/q_2$，不能让分母为零。应先做还原或在整数关系中消元。

</div>


## 第二十二章

[返回章末习题](22_acyclic_based_complexes_and_reidemeister_torsion.md#习题)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解 22.1。** 边界矩阵可逆，链复形无同调。把 $C_1$ 标准基的像作 $B_0$ 基，可得第零次行列式为 $6$、第一次为 $1$，因而挠量为 $1/6$。将 $C_1$ 的第一基向量加倍，会把边界矩阵第一列加倍，或者按基变换公式在度一乘 $2^{-1}$，故新的挠量是 $1/12$。同调未变，变的是指定基。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解 22.2。** $d_1d_2=6-6=0$，两张非零边界的秩均为一，故链无同调。取 $b_1=(2,3)$，其提升是 $C_2$ 的标准基。若选 $b_0=1$，可用 $(1/3,0)$ 提升；$C_1$ 的比较行列式为 $-1$，其余两个为 $1$，所以挠量为 $-1$。若改选 $b_0=2$，可用 $(0,-1)$ 提升；第零次比较行列式是 $2$，第一次是 $-2$，第二次仍是 $1$。交替乘积 $2^{-1}(-2)=-1$，确与第一选择相同。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解 22.3。** 把每个 $b_i$ 和对应的提升都向上移一度。它们相对于随链群移动的指定基的比较矩阵保持不变，但指数 $(-1)^{i+1}$ 变成 $(-1)^{i+2}$，所以每个因子都取倒数。题目特意保留边界矩阵原样；若换成带边界负号的常用平移约定，还需相应调整提升，得到的额外改变至多是可单独跟踪的符号。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解 22.4。** 一次边界经特征求值为 $i-1$，故挠量为 $(i-1)^{-1}=(-1-i)/2$，模长为 $1/\sqrt2$。把边的提升平移两步会把指定的一次基乘 $i^2=-1$，因而挠量乘 $(-1)^{-1}=-1$。这不改变模长；在除去 $\pm\chi(G)$ 的挠量类里也不改变结果。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解 22.5。** 写旧的零次基为 $c_0$。由 $d^2e=-df+3d c_1=-df+6c_0$ 得 $df=6c_0$。取 $f'=f-3c_1$，便有 $df'=0,de=-f'$，基变化行列式为一。新增部分是边界为 $-1$ 的两项链，挠量变化至多一符号。若按指定一次基 $(c_1,f)$ 计算，取 $b_0=2c_0$ 由 $c_1$ 提升，$b_1=3c_1-f$ 由 $e$ 提升，则一次比较行列式是 $1$，其余比较行列式是 $2,1$，交替乘积仍为 $1/2$。符号核对要和选定的胞腔排序放在一起。

</div>

## 第二十三章

[返回章末习题](23_lens_space_join_cells_and_reidemeister_torsion.md#习题)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解 23.1。** $2$ 模 $5$ 的逆元为 $3$，故 $\partial_1=t-1$、$\partial_2=1+t+t^2+t^3+t^4$、$\partial_3=t^3-1$。在 $\eta$ 处，轨道和为零而两个奇数次边界非零，挠量为 $[(\eta-1)(\eta^3-1)]^{-1}$ 的类。若反而取 $t=1$，则边界分别为 $0,5,0$，得到普通同调 $H_0=H_3=\mathbb Z$、$H_1=\mathbb Z/5$、$H_2=0$。普通整数链不无同调，不能把它代入本章的挠量定义；它同时忘掉了 $q=2$ 这项选择。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解 23.2。** 设 $rq\equiv1\bmod p$。若改用 $q'=r$，它的逆元为 $q$。将原来的特征值 $\eta$ 改标为 $\eta^r$，则新分母是 $(\eta^r-1)((\eta^r)^q-1)=(\eta^r-1)(\eta-1)$，与原式相同。因 $r$ 可逆，该变换对非平凡特征是置换。若 $q'=-q$，其逆元为 $-r$，而
$$
\eta^{-r}-1=-\eta^{-r}(\eta^r-1).
$$
因 $|\eta^{-r}|=1$，所以同一个特征的分母模长就不变。两种情况都得到同一个无序模长表，但这些计算本身只证明某项不变量相同。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解 23.3。** 记 $\zeta=e^{2\pi i/p}$，由
$$
\frac{z^p-1}{z-1}=\prod_{a=1}^{p-1}(z-\zeta^a)
$$
在 $z=1$ 的取值得 $\prod_{a=1}^{p-1}|1-\zeta^a|=p$。乘 $r$ 在非零模 $p$ 剩余类上是置换，即使 $p$ 合数也是如此。故式 (23.2) 的分母全部相乘为 $p^2$，挠量模长之积为 $p^{-2}$。这个积只依赖 $p$，所以 $L(7,1),L(7,2)$ 在此粗化下相同；它们的完整多重集却已由最大项区分。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解 23.4。** $3$ 模 $7$ 的逆元是 $5$。乘 $5$ 在按正负配对的三个指标上作循环 $1\to2\to3\to1$，故分母无序表为 $s_1s_2,s_2s_3,s_3s_1$。它与 $q=2$ 相同，与 $q=1$ 不同。挠量模长相同并不自行给出同胚。这里可直接构造：交换 $S^3$ 的两个复坐标，把权 $(1,2)$ 变成 $(2,1)$；以 $\zeta^2$ 重选生成元即为 $(1,4)$，再对第二坐标作复共轭得到 $(1,-4)=(1,3)\bmod 7$。两步坐标变换都在球面上给出同胚，因而下降为两个轨道商的同胚；不需要声称它保定向。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解 23.5。** 在模长相等的交界环面，原两个角度以 $\mathbb Z^2$ 为周期，取商还识别平移 $(1/p,q/p)$，故目标周期格就是题中的格。第一实心环面围绕 $z_2=0$ 的核心，第二坐标角度绕一周给其子午线 $\mu_1=(0,1)$；绕核心一次的经线可取 $\lambda_1=(1/p,q/p)$。这两向量确为边界的一组基，因为另一整周期 $(1,0)=p\lambda_1-q\mu_1$。第二实心环面的核心是 $z_1=0$，其子午线就是这个第一角度整圈。粘合后 $\mu_1$ 被第一实心环面杀掉，第二子午线关系成为 $p\lambda_1=0$。经第二章的属一粘合计算，这正给 $H_1=\mathbb Z/p$，独立核对了普通胞腔求值的结果。

</div>

## 第二十四章　绕底圆越来越多次，挠同调的大小怎样增长

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

$a=3$，递推给 $u_4=47,u_5=123$，$u_6=3\cdot123-47=322$，$u_7=3\cdot322-123=843$。故 $\tau_6=320,\tau_7=841$。直接相乘，
$$
A^2-I=\begin{pmatrix}4&3\\3&1\end{pmatrix},
\qquad A^3-I=\begin{pmatrix}12&8\\8&4\end{pmatrix}.
$$
前一矩阵行列式为负五、元素最大公因数一，所以 $G_2\simeq\mathbb Z/5$。后一行列式为负十六、元素最大公因数四，故其两个 Smith 因子都是四，$G_3\simeq(\mathbb Z/4)^2$。这些例子核对了递推给出的两个阶五和十六，并提供了递推没有直接给出的群结构。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

令 $N=\begin{pmatrix}0&3\\0&0\end{pmatrix}$，则 $N^2=0$、$A=-I+N$。当 $m$ 奇数，$B_m=-2I+mN=\begin{pmatrix}-2&3m\\0&-2\end{pmatrix}$，行列式四且最大公因数 $\gcd(2,3m)=1$，故 $G_m\simeq\mathbb Z/4$。当 $m$ 偶数，$B_m=-mN$，只有一个非零元素 $-3m$，于是 $G_m\simeq\mathbb Z\oplus\mathbb Z/(3m)$。具体 $m=1,2,3,4$ 时依次为 $\mathbb Z/4$、$\mathbb Z\oplus\mathbb Z/6$、$\mathbb Z/4$、$\mathbb Z\oplus\mathbb Z/12$。再添底圆自由因子才是完整一次同调。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

$A^2=-I,A^3=-A,A^4=I$。当 $m$ 余一或三时，$A^m-I$ 行列式二、元素最大公因数一，故 $G_m=\mathbb Z/2$、$b_m=1,\tau_m=2$。当 $m$ 余二，$A^m-I=-2I$，所以 $G_m=(\mathbb Z/2)^2$、$b_m=1,\tau_m=4$。当 $m$ 被四整除，$A^m-I=0$，得到 $G_m=\mathbb Z^2$、$b_m=3,\tau_m=1$。最后一种是两个自由纤维方向都留下来，挠子群平凡，而不是一个含零个元素的群。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

第一箭头把 $[v]\in G_m$ 变为 $[P_{m,q}v]\in G_n$，再投回 $G_m$ 得 $[P_{m,q}v]$。由于在 $G_m$ 中 $A^m$ 的作用为恒等，每一项 $A^{jm}v$ 都与 $v$ 同类，故该值为 $q[v]$。但另一顺序是在 $G_n$ 上求 $[P_{m,q}v]$，只知 $A^n$ 为恒等，通常不知 $A^m$ 为恒等，所以不能逐项换成 $v$。反例为迹三的标准矩阵、$m=1,q=2$：$G_1$ 平凡而 $G_2=\mathbb Z/5$，从 $G_2$ 投到 $G_1$ 再嵌回是零映射；乘二却是非零映射。这也说明两份整余群中的关系要分别核查。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

$\lambda$ 为实数，由（24.5）得
$$
\left|\frac{\tau_m}{|\lambda|^m}-1\right|
=|(1-\lambda^{-m})^2-1|
=|-2\lambda^{-m}+\lambda^{-2m}|
\le2|\lambda|^{-m}+|\lambda|^{-2m}.
$$
若 $\lambda<-1$，奇数 $m$ 时 $\lambda^{-m}<0$，故 $1-\lambda^{-m}>1$，平方大于一；偶数 $m$ 时 $0<\lambda^{-m}<1$，故平方小于一。两种都逼近一，但可能从不同侧接近。

</div>

## 第二十五章　无限循环覆盖只差一圈，为什么要用 Laurent 多项式记同调

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

矩阵的两列给 $te_1=e_1$、$te_2=2e_1+e_2$，这就是 $tI-A$ 的两列关系。从第一式得 $t^{-1}e_1=e_1$，第二式左乘 $t^{-1}$ 整理得 $t^{-1}e_2=e_2-2e_1$。迭代正向作用得 $t^3e_1=e_1,t^3e_2=6e_1+e_2$。所以令 $t^3=1$ 后恰添关系 $6e_1=0$；没有针对 $e_2$ 的新关系，因为 $A^3-I$ 的像正是 $6\mathbb Z e_1$。周期商为 $\mathbb Z\oplus\mathbb Z/6$，添上底圆自由方向，$H_1(T_{f^3};\mathbb Z)=\mathbb Z^2\oplus\mathbb Z/6$。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

$\Delta_f(t)=(t+1)^{2g}$。当 $m$ 偶数，$A^m-I=0$，所以一次同调为 $\mathbb Z^{2g+1}$。当 $m$ 奇数，$A^m-I=-2I_{2g}$，一次同调为 $\mathbb Z\oplus(\mathbb Z/2)^{2g}$。若 $g>0$，乘积（25.6）仅当单位根列表包含负一即 $m$ 偶数时为零；奇数次的绝对值为 $2^{2g}$，核对挠阶。若 $g=0$，曲面一次同调为零，空行列式 $\Delta_f(t)=1$，乘积永不为零，两种情况的覆盖同调都只是 $\mathbb Z$。这避免将空谱误作有负一特征值。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

$\Delta_f(t)=t^2+1$，特征值为 $\mathrm{i},-\mathrm{i}$，各几何重数一。$m=1$ 时乘积仅在 $1$ 求值，为二；无相符特征值，$b_1=1$。$m=2$ 时乘积为 $\Delta_f(1)\Delta_f(-1)=4$，仍无单位根相符，$b_1=1$。$m=4$ 时单位根包括 $\mathrm{i}$ 和 $-\mathrm{i}$，乘积为零，而这两个相符特征值各贡献一维，故 $b_1=1+1+1=3$。在后一情形不能用零乘积当挠阶；直接知 $A^4=I$，所以没有挠元（除零类）。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

二者特征多项式均为 $(t-1)^2$。对 $A$，有 $A^m-I=0$，故周期商为 $\mathbb Z^2$。对 $B$，设 $N=B-I$，则 $N^2=0$，$B^m-I=mN=\begin{pmatrix}0&4m\\0&0\end{pmatrix}$，所以周期商为 $\mathbb Z\oplus\mathbb Z/(4m)$。两个覆盖一次同调的自由秩分别是三与二。虽然单位根一的代数重数都是二，$A-I$ 的核维数为二而 $B-I$ 的核维数只有一；（25.7）读取的是这些几何重数，不是多项式的重根次数。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

按直和矩阵取行列式，
$$
\Delta_f(t)=(t^2-3t+1)(t+1)^2=t^4-t^3-4t^2-t+1.
$$
周期商是两个整数二阶余核的直和。对于 $A$，前三次分别为平凡群、$\mathbb Z/5$、$(\mathbb Z/4)^2$（由第二十四章算式）。对于 $C$，奇数次 $C^m-I=-2I$，余核 $(\mathbb Z/2)^2$；偶数次为零矩阵，余核 $\mathbb Z^2$。添上底圆方向后，三次覆盖的一次同调分别为
$$
\mathbb Z\oplus(\mathbb Z/2)^2,\qquad
\mathbb Z^3\oplus\mathbb Z/5,\qquad
\mathbb Z\oplus(\mathbb Z/4)^2\oplus(\mathbb Z/2)^2.
$$
故自由秩依次为一、三、一，有限挠阶依次为四、五、六十四。第二次覆盖的全行列式为零，但仍有五阶挠子群，因为两个辛平面中只有一个出现了秩损失。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

这里 $H^1(F)=0$，$H^0(F)$ 与 $H^2(F)$ 各为 $\mathbb Z$，单值变换在后二者上均为恒等。由 (26.2)，$H^1(Y)=\mathbb Z\theta$，且限制 $H^2(Y)\to H^2(F)$ 是同构，故 $H^2(Y)=\mathbb Z\sigma$，其中 $\langle i^*\sigma,[F]\rangle=1$ 确定符号。流形连通、闭而定向，故 $H^0(Y)\cong H^3(Y)\cong\mathbb Z$。由纤维对偶公式 (26.3)，
$$
\langle\theta\smile\sigma,[Y]\rangle
=\langle i^*\sigma,[F]\rangle=1.
$$
纤维邻域、帽积和两张积图均无需全空间有一条由不动基点构造的闭路；若需验证 $\theta$ 本原，跨柱取普通路径即可。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

$A-I=\begin{pmatrix}-1&-1\\1&-1\end{pmatrix}$ 的行列式为 $2$，含有单位项，故核为零，余核为 $\mathbb Z/2$。于是四次上同调群依次为 $\mathbb Z,\mathbb Z\theta,\mathbb Z\sigma\oplus\mathbb Z/2,\mathbb Z\mu$；取 $\sigma$ 限制至纤维为正生成元，取 $\langle\mu,[Y]\rangle=1$。底圆类 $\theta$ 的平方为零；与任意二次挠类 $\tau$ 相乘落到无挠的 $H^3$，所以 $\theta\smile\tau=0$。纤维对偶给 $\theta\smile\sigma=\mu$。除此之外，所有正次数类的乘积由线性和交换律从这条式子得到，次数超过三的则全部为零。例如 $\theta\smile(n\sigma+\epsilon\tau)=n\mu$，与 $\sigma$ 的提升选择无关。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

$NL=4\mathbb Zu$，且 $i^*x=2u$。其陪集 $[2u]$ 非零且两倍在 $NL$ 中，故由 (26.5) 和乘积同态性，$\theta\smile x$ 的阶为 $2$。所有一次类限制都形如 $nu$，交数 $\omega(2u,nu)=0$，故 $(\theta\smile x)\smile H^1(Y)=0$，因为三次上同调由在基本类上的取值决定。也可从 $H^3(Y)$ 无挠直接看到这点。一类的阶为 $2$ 说的是它在二次群中非零；与一次类的配对只看到二次群的自由部分。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

若 $p_m$ 为源空间投影，底圆上的交换关系是 $p q_m=d_m p_m$，其中 $d_m$ 为正向度数 $m$ 的圆周覆盖。故 $q_m^*\theta=p_m^*d_m^*\eta=m\theta_m$。用全空间度数直接计算，$q_{m*}[T_{f^m}]=m[T_f]$，所以所求配对为 $m\omega(a,b)$。另一条路线是限制到同一个带的内部一个纤维，$q_m$ 在这张纤维上恒等，因而 $q_m^*\tilde a,q_m^*\tilde b$ 分别提升 $a,b$ 到 $T_{f^m}$；再用 $m\theta_m$ 和 (26.4)，也得 $m\omega(a,b)$。取 $A=-I$ 和 $m=2$ 时原空间的 $K$ 为零，所有一次类拉回后都限制为零；而双覆盖的 $\ker(A^2-I)$ 是整个 $\mathbb Z^2$，可以取一对交数为 $1$ 的纤维类产生非零三重配对。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

固定 $\gamma$ 并从任意提升 $x$ 中减去 $\langle x,[\gamma]\rangle\theta$，所得仍提升 $a$，且在 $\gamma$ 上取值零。其他初始提升形如 $x+n\theta$，减去的系数也随之加 $n$，所以所得唯一。唯一性与加法兼容，得到分裂 $s_\gamma$。

任意另一分裂 $s$ 都唯一形如 $s(a)=s_\gamma(a)+\lambda(a)\theta$，其中 $\lambda:K\to\mathbb Z$ 为同态。由于 $L/K\cong NL$ 自由，群包含 $K\subset L$ 分裂，故 $-\lambda$ 可延拓到 $L$ 上的整数值同态。一次整上同调和一次整同调的对偶将这个延拓写成 $a\mapsto\langle a,\beta\rangle$，其中 $\beta\in H_1(F)$。选表示 $\beta$ 的纤维闭路并选交接基点（若原基点不在这张纤维内可先沿路径换基点），与 $\gamma$ 串联得 $\gamma'$。底圆绕数仍为 $1$，而
$$
\langle s(a),[\gamma']\rangle
=\lambda(a)+\langle a,\beta\rangle=0 .
$$
由唯一性 $s=s_{\gamma'}$，这就穷尽所有可能分裂。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

$K=\mathbb Zu_1\oplus\mathbb Zu_2$，两基向量分属不同辛平面而相互正交，故 $R=K$。整数像是 $4\mathbb Zu_1\oplus6\mathbb Zu_2$，全在 $K$ 内，因此
$$
R/(K\cap NL)\cong\mathbb Z/4\oplus\mathbb Z/6.
$$
$a$ 的两个分量余类各有阶 $2$，故其底圆乘积有阶 $2$；$b$ 的两个余类分别有阶 $4,6$，故其底圆乘积有阶 $\operatorname{lcm}(4,6)=12$。这两个类都在任何三重配对中消失，但有不同的整数阶，不能靠实数或有理数运算恢复。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

$K=\mathbb Zu_1\oplus\mathbb Zv_1\oplus\mathbb Zu_2$，$NL=5\mathbb Zu_2$，所以有理根基为 $\mathbb Qu_2$，且限制形式的非退化部分是第一块，秩为二。$L/NL=\mathbb Z^3\oplus\mathbb Z/5$。经曲面对偶这就是一次同调的纤维商，再加底圆生成元得到 $H_1(T_f)\cong\mathbb Z^4\oplus\mathbb Z/5$。第一块配对值是 $\omega(u_1,v_1)=1$，故相应三重杯积在基本类上取 $1$；$u_2$ 的陪集有阶 $5$，故相应二次杯积有阶 $5$。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

有限和在左乘 $A$ 后循环换位，所以 $AP=P$，表明像在 $\ker N$ 中；在 $\ker N$ 上每项为恒等，故 $P$ 在那里是恒等。另一方面 $PN=(A^m-I)/m=0$，即 $P$ 把 $\operatorname{im}N$ 消去。因此两空间的交必为零，由 (27.2) 有 $R=0$。推论 27.2 说明底圆乘积的像没有非零挠类，这并非说整个 $H^2$ 没有挠。例如环面上 $A=-I$ 的平方是恒等，$NL=2\mathbb Z^2$，由 (26.2) 得 $H^2(T_f)\cong\mathbb Z\oplus(\mathbb Z/2)^2$；此时 $K=0$，这些挠类均不是 $\theta$ 与一次类的乘积。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

四列分别为 $e_1,\ e_1+e_2,\ e_3-e_4,\ e_4+e_1+e_2$。第一、第三列配对为 $1$；第二、第四列配对也为 $1$；第一与第二、第一与第四、第二与第三的配对均为零，第三与第四的配对为 $-1+1=0$。故列间配对和原基完全相同，$A$ 保辛。减去恒等后
$$
Ne_1=0,\quad Ne_2=e_1,\quad Ne_3=-e_4,\quad Ne_4=e_1+e_2.
$$
像在有理和整数下均由 $e_1,e_2,e_4$ 张成，核为第一坐标线。因此 $d=1$，且 $N^2e_1=N^2e_2=0$，$N^2e_3=-e_1-e_2$、$N^2e_4=e_1$ 独立，得 $d_2=2$。从 $e_3$ 起沿链依次变为 $-e_4,-e_1-e_2,-e_1,0$，前三次及起点独立，链长度为四。根基是 $\mathbb Qe_1$，其整数点已经包含在整数像内；余核只余 $\mathbb Ze_3$，没有挠。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

写 $V_0=\begin{pmatrix}1&0\\1&1\end{pmatrix}$。$UV_0^{-1}U=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$，其平方为 $-I_2$，所以 $-I_2$ 和 $(-I_2)U_{-1}=\begin{pmatrix}-1&1\\0&-1\end{pmatrix}$ 都由把手上的扭转实现。$U_4,U_1$ 分别为四次和一次剪切，同样可实现。

前一个新块减恒等得 $\begin{pmatrix}-2&1\\0&-2\end{pmatrix}$，行列式为 $4$ 且有单位项，因此余核为 $\mathbb Z/4$；第一把手乘恒等的余核为 $\mathbb Z^2$。后一矩阵减恒等后，两块余核分别为 $\mathbb Z\oplus\mathbb Z/4$ 与 $\mathbb Z$。故两种 $H_1$ 都是 $\mathbb Z^3\oplus\mathbb Z/4$，包括同一底圆秩一。前者固定辛平面给 $\theta$ 和两提升的三重配对值 $1$，后者的两个固定向量相互正交，给值零。两个 $H^1$ 的秩都为三。一次类平方虽然只由交换律推出其两倍为零，但再乘一次类后，结果落到 $H^3=\mathbb Z$，必为零。因此三重形式仍是交替的，分别由一个基三元组的值 $1$ 和 $0$ 确定，两种上同调环不能同构。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解 28.1。** 代 $z=i$，得 $z_0=i$、$z_1=(1+i)/2$、$z_2=1+i$。其主辐角分别为 $\pi/2,\pi/4,\pi/4$，和为 $\pi$，每个角分别出现在对应的两条相对边。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解 28.2。** 原次序的交比是 $2i/(1+i)=1+i$。新次序中，分子为 $(1-(1+i))(0-2)=2i$，分母为 $(1-2)(0-(1+i))=1+i$，所以仍是 $1+i$。这正是保持形状的相对边互换。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解 28.3。** 有
$$
\frac1{1-z}=\frac{1-x+iy}{(1-x)^2+y^2},
\qquad
\frac{z-1}{z}
=1-\frac{x}{x^2+y^2}+i\frac{y}{x^2+y^2}.
$$
两者虚部均为正。直接乘为 $z(z-1)/(z(1-z))=-1$。这里三角形三个角的解释将主辐角和固定为 $\pi$，并非只知道模 $2\pi$ 的和。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解 28.4。** 六个形状的积为 $e^{2\pi i}=1$，二面角和为 $2\pi$，是普通的边邻域。十二个的积也为一，但二面角和是 $4\pi$。沿轴虽然没有位移，法向截面却走了两圈，所以不是普通双曲边。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解 28.5。** 总角度为 $6(\pi/3)=2\pi$，积为 $2^6e^{2\pi i}=64$。回返作用使轴上高度 $t$ 变为 $64t$，沿向上的轴的有向位移为 $\int_t^{64t}ds/s=\log64$。角度填满圆周，但是回来的不是原轴点，因而普通边的条件不成立。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**解 29.1。** 对称关系给 $x-1=-y$、$y-1=-x$。在 $h=1$ 时 $x/y=(-3+4i)/5$，故 $s_1=s_3=(-3+4i)/5$，而 $s_2=(y/x)^2=(-7+24i)/25$。三者虚部正；中间形状是首形状的逆平方，所以乘积为一。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**解 29.2。** 旧块 $(a,b,c,d)$ 沿第一对顶点 $ab$ 的形状是 $x$。在旧块 $(a,c,b,e)$ 中共有同一外边 $ab$，但它现在连接第零和第二顶点；相应形状按 (28.2) 是 $1/(1-(1-y))=1/y$。积为 $x/y$，与新块 $(a,b,e,d)$ 在 $ab$ 处的形状相同。另两只新块分别缺少 $a$ 或 $b$，不参加这条边的外角合成。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**解 29.3。** 因 $y=\bar x$ 且 $\arg x=\theta\in(0,\pi/2)$，有 $s_1=s_3=e^{2i\theta}$、$s_2=e^{-4i\theta}$。首末两项总在上半平面。中间一项的虚部是 $-\sin(4\theta)$，在 $4\theta\in(0,2\pi)$ 内为正，当且仅当 $4\theta\in(\pi,2\pi)$。于是 $\theta>\pi/4$ 等价于 $h>1/2$，和测地半圆穿过底面内部的判据一致。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**解 29.4。** 此时 $\theta=\pi/3$，有 $x=1-y=e^{i\pi/3}$ 和 $e^{-4\pi i/3}=e^{2\pi i/3}$，三个新形状都是 $e^{2\pi i/3}$。代入 (29.2) 得等式。四面体非退化，其体积为正，所以一块旧块是新块体积的 $3/2$ 倍。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**解 29.5。** 此时 $\theta=\pi/4$，三个形状依次为 $i,-1,i$。形状 $-1$ 为实数，意味着该块的四理想点都在一张测地平面上，体积为零；不是正向三维理想四面体。尽管 $i(-1)i=1$，边的公式中已经缺少了正向非退化楔形的前提，代数积不能替代这一前提。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解 30.1。** 三条邻边所在竖直面在平面投影上分别通过 $0,1,z$ 的相应两点，故截面正是这个欧氏三角形缩尺 $1/Y$。三边长是 $1/Y,|z|/Y,|1-z|/Y$。底边 $01$ 原长为一，原三角形高为 $\operatorname{Im}z$，故截面积为 $\operatorname{Im}z/(2Y^2)$。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解 30.2。** 线段映到高度 $2Y$ 的水平面，坐标向量在平面旋转 $90^\circ$ 并放大二倍。若原坐标长度为 $\ell$，双曲截面长度是 $\ell/Y$；新坐标长度为 $2\ell$，新的双曲截面长度是 $2\ell/(2Y)=\ell/Y$，不变。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解 30.3。** 从第一块 $Y$ 开始，第二块 $2Y$、第三块 $6Y$，沿最后一步回到 $(1/6)6Y=Y$，故配齐。若最后改为 $1/5$，回返高度成为 $6Y/5$；无论怎样统一缩放 $Y>0$，回返倍数总是 $6/5$，所以不存在三个相容高度。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解 30.4。** 横向每一方向的长度倍数都是 $e^{-s_0}$，故面积为 $Ae^{-2s_0}$，尾部体积为 $\int_{s_0}^\infty Ae^{-2s}ds=(A/2)e^{-2s_0}$。沿任一路径，长度元至少为 $|ds|$，从 $s_0$ 走到 $S$ 已至少 $S-s_0$；让 $S\to\infty$ 就是无限长度。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解 30.5。** 固定点满足 $(1-a)z=b$，所以 $a\ne1$ 时唯一固定点是 $z=b/(1-a)$。万能覆盖的非恒等甲板变换不能固定任何点，否则由提升唯一性它就处处是恒等。又因平坦定向环面的甲板变换保持取向，平面等距的线性部分只能是这样的复数 $a$，故只剩 $a=1$ 的平移。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解 31.1。** $\widehat L^2=p^2+q^2$，阈值要求和不超过二。非零本原整数对按整体变号选代表，就是 $(1,0),(0,1),(1,1),(1,-1)$，前两个长度一，后两个长度 $\sqrt2$。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解 31.2。** 对 $(u,v+u)$，$\tau'=\tau+1$，新坐标为 $(p-q,q)$，分子分母都不改。对 $(v,-u)$，$\tau'=-1/\tau$，新坐标为 $(q,-p)$。这时 $p'+q'\tau'=q+p/\tau=(p+q\tau)/\tau$，且 $\operatorname{Im}\tau'=\operatorname{Im}\tau/|\tau|^2$，相同的因子在比中抵消。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解 31.3。** $\widehat L^2=p^2/4+4q^2$。若 $q=0$，本原性要求 $p=\pm1$；若 $q=\pm1$，达到阈值需要 $p=0$；若 $|q|\ge2$ 已经超出。只有 $(1,0),(0,1)$ 两种斜率。$2u,3u,4u$ 是同一方向上重复绕行的向量，不是新的本原方向。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解 31.4。** 取边长 $s$，面积 $s^2\sin(\pi/3)=1$ 给 $s=\sqrt{2/\sqrt3}$。格向量平方长度为 $s^2(p^2+pq+q^2)$，所以最短条件为 $p^2+pq+q^2=1$。因左侧又是 $(p+q/2)^2+3q^2/4$，只需检查 $q=0,\pm1$。解按整体变号恰给 $(1,0),(0,1),(1,-1)$ 三条不带方向的斜率。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解 31.5。** 按单位面积格的基本域估计，带方向的非零点数为 $\pi R^2+O_{\Lambda_0}(R+1)$，按整体变号配对后主项为 $\pi R^2/2$。本原对的主项为 $3R^2/\pi$，两者相除趋于 $6/\pi^2$。最短的少数对可能和该比例差得很多，此结论只关于 $R\to\infty$。

</div>


## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解 32.1。** $f_-$ 送到 $f_+$，即右列 $(0,1)$ 保持纤维，最小交数零。虽然第一列带有四份 $f_+$，这只是截面方向的扭转，不改变纤维圆。式 (32.2) 的交集是无限循环中心，可用接缝内共同的 $f_+$ 作为生成元。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解 32.2。** 交换粘合将 $f_-$ 送到 $s_+$，两斜率为 $(1,0)$ 和 $(0,1)$。公共接缝群是 $\mathbb Z^2$，这里一个子群只占第一坐标、另一个只占第二坐标，交只有零，即群的单位。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解 32.3。** 行列式 $1-2=-1$，两纤维斜率为 $(2,1)$ 和 $(0,1)$，最小交数是二。由 §32.3，当 $b=2\ne0$ 时，没有非平凡元素中央化某个有限指数子群；正常无限循环群的生成元必中央化保持它正向的指数至多二子群，所以这样的正常子群不存在。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解 32.4。** 若一个约化词 $w$ 不是 $x$ 的幂，可写为 $x^r v x^s$，其中 $v$ 非空、首尾都不是 $x^{\pm1}$。则 $w x^2 w^{-1}=x^r v x^2 v^{-1}x^{-r}$ 约化后仍含 $v$ 的非 $x^{\pm1}$ 字母，不可能等于 $x^2$。所以与 $x^2$ 交换的 $w$ 必为 $x$ 的幂。同理，与 $y^3$ 交换使它为 $y$ 的幂，两条件合起来只有单位。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解 32.5。** 若 $gA_-g^{-1}=A_-$，则 $g$ 把 $A_-$ 在陪集树上的固定点全体送到其自身。这个固定点只有 $A_-$，故 $g$ 固定该顶点，属于顶点稳定子 $A_-$。反向包含显然。论证需要唯一固定点；接缝群单射给出 事先所需的子群识别，却不足以单独取代这一步。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**解 33.1。** 由 (33.2)，自由秩为 $2+4=6$，另有 $\mathbb Z/5\mathbb Z$，接缝像就是这五阶项。关系为 $[f_-]=-4[f_+]=[f_+]$，后一个等号按五取模。因 $b=1\ne0$，基本群的中心平凡，不能把这条五阶同调类当成中心元。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**解 33.2。** $A_0$ 的行列式是 $-1$，$A_1$ 的是 $7-8=-1$。两者 $c=4$，自由秩均为两块把手数之和，余下都是 $\mathbb Z/4\mathbb Z$。但 $A_0$ 有 $b=0$，基本群中心为 $\mathbb Z$；$A_1$ 有 $b=2$，中心平凡。同胚会诱导基本群同构，而同构必保中心，所以不可能同胚。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**解 33.3。** 交换矩阵给 $c=1,d=0$，故 (33.1) 使 $[f_+]=[f_-]=0$。在基本群中，接缝 $\mathbb Z^2$ 注入，两纤维分别是该群的两个原始方向，当然都是无限阶。消失发生在交换化以后，因此并不造成环面上的零伦圈或压缩盘。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**解 33.4。** 因行列式负一，有 $A^{-1}=\begin{pmatrix}-d&b\\c&-a\end{pmatrix}$。两条非对角项仍是 $b,c$，故纤维交数和环面像的同调阶不变。反向关系给 $[f_+]=-a[f_-]$，而原式给 $[f_-]=d[f_+]$，合并后 $[f_+]=-ad[f_+]$；由于 $ad-bc=-1$，差额只是 $bc[f_+]=0$。当 $c=0$，两系数精确地互为逆，不必取模。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**解 33.5。** $c=0,d=1$，故两边界纤维在同调中相等，并生成最后一项自由 $\mathbb Z$。但 $b=3$，所以中心平凡，也没有正常无限循环子群。这个自由同调类只记录交换化后有一个额外生成元，不给未交换化的群规定一个全局纤维子群；原来的两斜率事实上相交三次，不能直接拼接成同一圈纤维。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**解 34.1。** 绕边界的回路对应绕单分支点一圈，故两层交换，边界原像连成一条圆。覆盖的 Euler 示性数为 $2\chi(D^2)-1=1$。连通可定向、一个边界圈、Euler 数为一，故曲面是圆盘。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**解 34.2。** $\bar v=(0,1)$，所以 $(0,0)$ 与 $(0,1)$ 配对、$(1,0)$ 与 $(1,1)$ 配对。$v'$ 有同一模二方向，端点配对一模一样；但两个原始整数向量不互为正负，环面的整斜率不同，粘合时不能只按端点配对合并。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**解 34.3。** 取补列 $(1,1)$，行列式 $3\cdot1-2\cdot1=1$；取补列 $(-1,-1)$，行列式为 $-1$。两者都与半转交换、都把第一坐标方向送到 $(3,2)$，因此下降后给出对应斜率的标记；区别是是否保环面的定向。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**解 34.4。** 对 $z$，先半转后平移给 $-z+a$，相反次序给 $-z-a$，在环面上相等恰当且仅当 $2a\in\mathbb Z^2$。这时平移会同时给四标点的所有模二标号加上同一个 $2a\bmod2$，所以每对的差不变。四分之一的非二阶平移不能这样下降。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**解 34.5。** 周期为 $2((2,3/2)-(1/2,0))=(3,3)$，模二差是 $(1,1)$；端点环面代表分别是 $(1/2,0)$ 与 $(0,1/2)$，在四点标记中为 $(1,0),(0,1)$。但 $(3,3)$ 非原始；因此这样的平面提升轨迹虽然可以是一条路径，却不能来自题设那种内部无标点、嵌入枕形球的弧。模二端点数据单独看不出这个嵌入障碍。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**解 35.1。** 第一组 $p$ 偶，故底链环有两个组件；覆盖的一阶同调为 $\mathbb Z/6$，$a$ 的自配对为 $-5/6=1/6\bmod\mathbb Z$。第二组 $p$ 奇，是一个底结；覆盖同调为 $\mathbb Z/7$，自配对为 $-2/7=5/7\bmod\mathbb Z$。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**解 35.2。** 代入 $\ell_B=\ell'_B-km_B$，斜率成为 $(q-kp)m_B+p\ell'_B$，故 $q$ 改为 $q-kp$。芯圆类没有改变，因为 $m_B$ 在 $B$ 中为零；新分数 $-(q-kp)/p=-q/p+k$ 与原分数模整数相同。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**解 35.3。** $(1,3)$ 的覆盖是 $S^3$，底链环一个组件；$(0,1)$ 的覆盖是 $S^1\times S^2$，底链环有两个组件。后一情形的芯圆类无限阶，不在挠子群中，也没有一个非零正倍数可用二维链填住，故不能把它代入 $-q/p$。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**解 35.4。** 从 $(0,0)$ 出发先走第一侧到 $(1,0)$，再走第二侧到 $(0,1)$，回第一侧到 $(1,1)$，最后走第二侧回 $(0,0)$。四点都在同一个四步循环上，因此闭链环只有一个组件，不是两个二步圈。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**解 35.5。** 两者对原选生成元读出的是 $-1/7$ 与 $-2/7$，但改变生成元允许把分子乘单位平方。在模七中 $2=3^2$，所以第一份用三倍生成元时读数为 $-9/7=-2/7\bmod\mathbb Z$，两份配对同构。因此这一不变量不能区分它们；只有配对不等价才能推出无保向同胚，配对相同本身不给完整分类。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**解 36.1。** 盘的第一同调为零，故两份包含矩阵都是空矩阵，覆盖 Alexander 模是零模。其第零 Fitting 理想正是单位理想（不需额外关系即可呈示零模），与约定的空行列式一相符。于是 Alexander 多项式取一；若约定为零，便错误地把零模读成具有非平凡自由部分的呈示。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**解 36.2。** 链接数在两个循环变量中双线性，且推离与取整数和相容，故 $V'=P^{\mathsf T}VP$。于是新呈示矩阵为 $P^{\mathsf T}(tV-V^{\mathsf T})P$；因 $\det P=\pm1$，取行列式前后相差 $(\det P)^2=1$。因此单纯换基甚至不需要另乘 $t$ 的单位幂。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**解 36.3。** $V-V^{\mathsf T}=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$，而 $tV-V^{\mathsf T}=\begin{pmatrix}t-1&-1\\t&t-1\end{pmatrix}$。故 $\Delta(t)=(t-1)^2+t=t^2-t+1$，在 $1,-1$ 两点的值分别为一、三。且 $t^2\Delta(t^{-1})=1-t+t^2=\Delta(t)$，核对了互反关系。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**解 36.4。** 令 $s=t-1$，矩阵为 $\begin{pmatrix}as&bs-1\\(b+1)s+1&cs\end{pmatrix}$。两个非对角项相乘为 $b(b+1)s^2-s-1$，所以行列式为 $(ac-b(b+1))s^2+s+1$，即所给式子。在 $t=-1$ 时等于 $4(ac-b(b+1))-1$，恒为奇数。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**解 36.5。** 呈示矩阵为 $\begin{pmatrix}0&-1\\t&0\end{pmatrix}$，行列式 $t$ 本身就是 Laurent 单位，故可正规化为多项式一。多项式按最大指数减最小指数定义的不随单位幂改变的次数为零，而该曲面第一同调秩二。这表明矩阵大小给次数上限，却不保证最高和最低项实际上都非零；也不能从多项式一断言这一份所选曲面必为盘。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**解 37.1。** $V+V^{\mathsf T}=\begin{pmatrix}2&1\\1&2\end{pmatrix}$ 的行列式为三，而全部一阶子式的最大公因数是一，故 Smith 因子为 $1,3$。由 (37.3)，$H_1(\Sigma_2(K);\mathbb Z)\cong\mathbb Z/3$；单位因子对应零循环因子，不另产生自由部分。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**解 37.2。** $\det\begin{pmatrix}t-1&-1\\t&1-t\end{pmatrix}=-t^2+3t-1$，代 $t=-1$ 得负五。对称矩阵为 $\begin{pmatrix}2&1\\1&-2\end{pmatrix}$，行列式负五且矩阵中有单位一，Smith 因子为 $1,5$。因而一阶同调为 $\mathbb Z/5$。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**解 37.3。** $\Delta=t^2-t+1$。在三次单位根 $1,\zeta,\zeta^2$ 中，第一值为一；对另两根用 $\zeta^2+\zeta+1=0$ 得 $\Delta(\zeta)=-2\zeta$、$\Delta(\zeta^2)=-2\zeta^2$，乘积为四，故三重时一阶同调有限且阶四。六次单位根中恰有两个是多项式的根，它们是本原六次根。相应二阶矩阵有常数非对角项 $-1$，秩恰一，故两个根各给核维数一，其他四根给零核维。由 (37.4) 得自由秩二；乘积为零只反映行列式消失，不是一个有限群的阶数，也未说明挠部分为何物。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**解 37.4。** 对称矩阵是 $\begin{pmatrix}6&3\\3&6\end{pmatrix}$，行列式为二十七，全部一阶子式的最大公因数为三，故第二 Smith 因子为 $27/3=9$。一阶同调是 $\mathbb Z/3\oplus\mathbb Z/9$，并非循环群。$\Delta(-1)$ 的绝对值只给出二十七这一阶数，单凭这一数不能决定群的指数或各 Smith 因子。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**解 37.5。** 对任意 $n$ 次单位根，$\pm\zeta^j$ 均非零且模长一，所以 (37.4) 给自由秩零，(37.5) 给有限群阶一，即 $H_1=0$。但一阶整数同调只记录基本群的交换化；其消失并不自动证明基本群平凡。这个计算尚不能当作三维球面判据。若能再证明闭连通三流形的基本群平凡，才可使用三维 Poincaré 定理得球面；这里没有提供这一步。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**解 38.1。** 令 $s=t-1$，商环满足 $s^{p^k}=0$。若 $f=f_0+sg$、$f_0\in\mathbb F_p^\times$，其逆元为

$$
f_0^{-1}\sum_{j=0}^{p^k-1}(-f_0^{-1}sg)^j,
$$

乘回去时只剩一份幂零项的高次幂，恰为零。Seifert 呈示矩阵的行列式在 $t=1$ 的值是 $\Delta(1)=1$，所以符合非零常数条件并可逆。通过伴随矩阵除以此单位行列式即可给出矩阵的逆元。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**解 38.2。** 模二只有相关不可约二次因子 $t^2+t+1$，其根阶为三，Smith 指数一。因此只要 $n$ 的奇数部分能被三整除，就贡献二维，否则零。列出的层数依次为 $3,4,6,9,12$，其奇数部分为 $3,1,3,9,3$，模二维数分别为 $2,0,2,2,2$。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**解 38.3。** 模三相关因子为 $t+1$、指数二。若除去 $3^k$ 的部分为偶数，贡献 $\min(2,3^k)$，否则零。因此 $n=2,6,8,9,18$ 的维数依次为 $1,2,1,0,2$。$2$ 与 $6$ 的与三互素部分同为二，但前者的局部商只含一次 $t+1$，后者由于 Frobenius 含 $(t+1)^3$，使呈示矩阵的整个二次因子都保留下来。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**解 38.4。** 呈示矩阵仍含单位 $-1$，故模五 Smith 形为 $(1,\overline\Delta)$。此时 $\Delta(t)=-t^2+3t-1$，模五为 $-(t+1)^2$。相关一次因子根为 $-1$，只在与五互素部分为偶数时出现，贡献 $\min(2,5^k)$。故 $n=2,4,5,10$ 的模五维数分别为 $1,1,0,2$。其中五重覆盖的结论与素数幂一般定理一致。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**解 38.5。** 当 $n=m$，$k=0$，截断指数上限一，所以两列表分别贡献 $2(1+1)=4$ 与 $2(0+1)=2$ 维。$n=3m$ 时截断指数上限三，分别贡献 $2(2+2)=8$ 与 $2(0+3)=6$ 维。两者行列式中的 $f$ 次数都是四，但各项分配不同，故截断后的维数不同。这是需保留初等因子的具体理由。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**解 39.1。** 递推 $S_0=2,S_1=3,S_n=3S_{n-1}-S_{n-2}$ 得到

$$
S_2=7,\quad S_3=18,\quad S_4=47,\quad S_5=123,\quad S_6=322.
$$

群阶为 $S_n-2$，所以第五、六重覆盖的群阶分别是 $121,320$。递推保留整数精度，无需求代数根的近似值。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**解 39.2。** 依据 $\gcd(6,n)$，$n=4,6,9,10,15$ 对应的公因子为 $2,6,3,2,3$。当公因子二时 $d=3$，贡献 $\Phi_3(1)^{\varphi(6)/\varphi(3)}=3$；为三时 $d=2$，贡献 $\Phi_2(1)^2=4$。第六重时公因子六而 $d=1$，积为零，呈示矩阵退化，一阶同调非有限。故依次为 $3,\text{非有限},4,3,4$，不能把第六重的零结果式当成挠群的阶。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**解 39.3。** $\varphi(12)=4$。对于 $n=2,3,4,6,8,12$，$d=12/\gcd(12,n)$ 分别为 $6,4,3,2,3,1$。$d=6$ 时 $\Phi_6(1)=1$；$d=4$ 与 $d=3$ 的 Euler 函数均为二，贡献分别是 $2^2=4$ 与 $3^2=9$；$d=2$ 时 $\varphi(2)=1$，贡献 $2^4=16$；$d=1$ 时结果式为零。因此列表为 $1,4,9,16,9,0$。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**解 39.4。** 二次多项式根为 $\rho=(3+\sqrt5)/2$、$\rho^{-1}$，而另一因子为 $\Phi_6$。若 $6\nmid n$，阶为

$$
\big(\rho^n+\rho^{-n}-2\big)
\begin{cases}
1,&\gcd(n,6)=1,\\
3,&\gcd(n,6)=2,\\
4,&\gcd(n,6)=3.
\end{cases}
$$

最后一因子在有限的正整数间取值，故沿非退化层的 $n^{-1}\log|H_1|$ 极限为 $\log\rho$。当六整除 $n$ 时 $\Phi_6$ 的因子产生零行列式，覆盖有正自由秩；此时要用完整呈示的核和整数 Smith 形，不能套有限群阶的乘积式。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**解 39.5。** 任何 $n$ 次单位根 $\zeta$ 满足 $|\zeta^k|=1$，乘上 $t^k$ 或符号只会改变单位根积的相位而不会改变模长。附加的零根在 $M(P)$ 中只贡献 $\max(1,0)=1$，负号也不改首系数绝对值。整数多项式非零首系数的绝对值至少一；若另一根的模大于一，$M(P)>1$，所以无单位圆根假设下的指数增长率 $\log M(P)>0$。次数只计根的数量，不测其模长与首系数；例如 $t^2-3t+1$ 与 $t^2-4t+1$ 同为二次且无单位圆根，但最大根不同，因而 Mahler 测度及增长率不同。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**解 40.1。** $9\lambda(x,y)=\lambda(9x,y)=0$，同样 $25\lambda(x,y)=0$。因 $9,25$ 互素，取它们的整数线性组合为一，直接得 $\lambda(x,y)=0$。同理所有不同主要部分正交；若某主要部分中元素与该部分皆正交，也自动与其他主要部分正交，故与全群正交。整体非奇异使元素为零，于是每一主要部分配对单射到其对偶，由两群基数相同即为非奇异。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**解 40.2。** 取新基 $u=e_1+e_2,\ v=e_1-e_2$，换基矩阵行列式 $-2$ 在模二十五下为单位。$u$ 的自配对分子二、$v$ 的自配对分子负二，彼此配对零，得到 $\operatorname{diag}(2,-2)/25$。行列式分子为 $-4$，在模五下为一，是平方；由 (40.1) 与 $I_2$ 合同。这里不必假设非零元素二自身为平方；成对的非平方块可以合同消去。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**解 40.3。** 模七的非零平方为 $1,2,4$。第一份行列式分子二为平方，第二份分子三非平方，故不合同。二维代谢条件为行列式平方类等于 $-1=6$ 的非平方类，所以第二份代谢，第一份不代谢。对第二份，向量 $(2,1)$ 的自配对分子 $4+3=7$ 模七为零，非零向量生成一阶七的全零子群；其阶为总群阶四十九的平方根，故为代谢子群。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**解 40.4。** 秩四，$m=2$，故 (40.3) 要求平方类 $(-1)^2=1$，$I_4$ 行列式为一，通过。显式取 $u=(1,1,1,0)$、$v=(0,1,-1,1)$，模三有 $u^{\mathsf T}u=v^{\mathsf T}v=3=0$、$u^{\mathsf T}v=1-1=0$。首尾坐标知线性无关，生成九阶全零子群，即代谢子群。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**解 40.5。** 若有代谢子群，则其阶平方是 $p^k$，所以 $k$ 必为偶数。若 $k=2j$，取 $p^jT$，其两个元素配对是分母 $p^{2j}$ 约掉后为整数的类，故全零，阶 $p^j$ 正是总阶的平方根。一般有限阿贝尔群的任一子群都按素数主要部分分解（取各素数分量可通过整倍数投影实现）；配对又在不同素数部分正交，于是 $L^\perp$ 也逐素数分解。$L=L^\perp$ 恰等价于每个主要分量为代谢子群；反向由它们的直和实现。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**解 41.1。** 若已在子群 $L'$ 上定义字符，加入元素 $v$，令 $m$ 为 $v+L'$ 在商中的阶，取 $\zeta\in\mathbb Q/\mathbb Z$ 满足 $m\zeta=\chi(mv)$（乘整数 $m$ 为满射）。在 $L'+\langle v\rangle$ 上置 $\chi'(w+jv)=\chi(w)+j\zeta$。不同表示之差的 $j$ 是 $m$ 的倍数，相应 $\chi(w)$ 的变化正被 $m\zeta$ 抵消，故良定义。有限步扩展到全群。对 (41.4)，杀掉 $K$ 的字符先定义在 $T/K$，经同构视作 $\operatorname{im}i_*$ 上的字符，按上述方法延拓到 $H_1(W)$。反向拉回自然杀掉核，故像恰为 $K$ 的消去子群。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**解 41.2。** 取生成元自配对为 $a/n^2$（$\gcd(a,n)=1$），对 $nu,nv$ 的配对为 $auv$ 模整数，即零。$nT$ 阶为 $n$，是总阶的平方根，由 (40.2) 即等于自身正交补。第 41.3 节只从围填推出这份代谢条件，未证明反向，因此无法凭其通过判定实际存在有理同调球。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**解 41.3。** 设 $Y$ 的自配对分子为单位 $a\bmod7$。$Y\#Y$ 的秩二行列式分子为 $a^2$，平方类正，而 $-1=6$ 在模七下非平方，故由 (40.3)、(41.5) 不能围填。$Y\#(-Y)$ 的分子为 $a,-a$，子群由 $(1,1)$ 生成，自配对零，且阶七，障碍通过。改为五后，$-1=4$ 为平方，$a^2$ 的平方类恰与 $-1$ 一致，所以同向连通和的链环障碍也通过；例如全零生成元 $(2,1)$ 的分子为 $a(4+1)=0\bmod5$。这不推出围填存在。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**解 41.4。** 从 $Y$ 挖去一个开三球，得到 $Y^\circ$。由 Mayer–Vietoris，$H_1(Y^\circ;\mathbb Z)\cong H_1(Y;\mathbb Z)$；有理系数下 $H_3(Y)\to H_2(S^2)$ 的边缘映射将基本类映到边界球面生成元（局部定向），故为同构，连同其他同调段得到 $Y^\circ$ 有理同调为点。令 $W=Y^\circ\times[0,1]$ 并圆滑角部，则 $W$ 有理同调为点，边界是 $Y\#(-Y)$。两端包含到积空间后均同伦于对同一 $Y^\circ$ 的识别，故在忽略取向的同调标号下，边界 $T\oplus T\to H_1(W)=T$ 的映射为 $(u,v)\mapsto u+v$，核为 $\{(u,-u)\}$。此反对角子群对配对 $\lambda_Y\oplus(-\lambda_Y)$ 全零且大小为 $|T|$，正是 (41.5) 的代谢子群。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**解 41.5。** 总群阶 $5^4=25^2$，满足第一道平方检验。但固定群为四维 $\mathbb F_5$ 空间，秩四对应 $m=2$，代谢要求行列式分子平方类为 $(-1)^2=1$。指定矩阵的行列式分子为二，而模五非零平方只有一、四，故非平方。由 (40.3) 无代谢子群，由 (41.5) 不能作为有理同调四球的边界。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**解 42.1。** 尾递推 $p_5=0,p_4=1,p_3=4,p_2=2\cdot4-1=7,p_1=3\cdot7-4=17$，负连分数 $17/7$。交矩阵负定，签名 $-3$，边界同调 $\mathbb Z/17$，首生成元自配对 $7/17$。由 (42.6) 第一列 $-(7,4,1)^T/17$。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**解 42.2。** 首权重 $\lceil13/5\rceil=3$，余数 $3\cdot5-13=2$，下一分数 $5/2$；其次权重三，余数 $3\cdot2-5=1$，下一分数 $2/1$ 终止。故表示为 $[3,3,2]^-$。尾递推从一、零开始得到 $2,5,13$，核对分子十三、分母五。边界群 $\mathbb Z/13$，首生成元的自配对 $5/13$。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**解 42.3。** 尾数为 $p_5=1,p_4=2,p_3=3,p_2=4,p_1=5$，逆矩阵第一列 $-(4,3,2,1)^T/5$。由关系得 $u_2=2u_1,u_3=3u_1,u_4=4u_1$，群阶五。末生成元自配对 $(4)^2(4/5)=64/5\equiv4/5$，因为 $4^2\equiv1\bmod5$。末元的倍数四在模五可逆，故它也是生成元；对于任意其他生成元，自配对一般要乘对应倍数的平方，不必总相同。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**解 42.4。** 四丛沿树逐步可缩交拼接，所以 $H_1=H_3=0,H_2=\mathbb Z^4$。中心列序放在首，矩阵为
$$
Q=\begin{pmatrix}
-2&1&1&1\\
1&-2&0&0\\
1&0&-2&0\\
1&0&0&-2
\end{pmatrix}.
$$
将中心行分别加半个叶行来消去非对角元，得到中心左上元 $-2+3/2=-1/2$，下三行不变，行列式为 $(-1/2)(-2)^3=4$。边界一次同调有限阶四，因此有理同调与 $S^3$ 相同。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**解 42.5。** 权重为一时递推 $p_i=p_{i+1}-p_{i+2}$，不能保证 $p_i>p_{i+1}$，所以正定与负连分数分母非零的证明都失去保障。链 $(1,1)$ 的尾递推 $p_3=1,p_2=1,p_1=0$，$Q=\left(\begin{smallmatrix}-1&1\\1&-1\end{smallmatrix}\right)$ 行列式零、秩一，边界一次同调自由秩一。整关系 $u_2=u_1$ 还说明此例没有额外挠元。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**解 43.1。** 单臂分数 $2/1,3/1,5/1$，故 $e=3-1/2-1/3-1/5=59/30$。正系数使矩阵负定，秩四、签名负四，边界群总阶 $(2\cdot3\cdot5)(59/30)=59$。$L=30$，中心阶亦为 $59$，因此中心生成 $\mathbb Z/59$ 整群，自配对 $30/59$。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**解 43.2。** $e=2-3/2=1/2$，全群阶 $8/2=4$，$L=2$，中心阶一故中心类为零；自配对 $2\equiv0$。整关系 $2u_i=u_0$、$u_1+u_2+u_3=2u_0$。由于中心类已知为零，剩下三阶二生成元满足和为零，消去一个即 $(\mathbb Z/2)^2$。中心类本身为零，自配对零当然一致；非奇异性要求若一个类与所有类配对为零则该类为零，不要求每个非零类的自配对都非零。中心不生成群不意味着完整配对退化。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**解 43.3。** $e=1-4/2=-1$，中心 Schur 块正，四臂块负，所以惯性指数 $(1,4,0)$，签名 $-3$，非负定情形。边界群阶 $16$，中心阶 $\operatorname{lcm}(2,2,2,2)|-1|=2$。总交矩阵非奇异，虽不负定，仍能使用逆矩阵配对公式。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**解 43.4。** 由中心 $b=2$ 增到三，$e$ 从零变为一，臂仍为四个 $-2$。故新的边界群有限，总阶 $1\cdot2^4=16$，自由秩零，中心阶 $2\cdot1=2$。且 $e>0$，整个五阶交矩阵负定；所以只改中心权重由负二为负三，确实就从半负定变成负定。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**解 43.5。** 负连分数 $[2,3]^-=5/3$、$[3,2]^-=5/2$，所以 $e=2-3/5-2/5=1$。全群阶二十五，$L=5$ 故中心阶五、自配对 $1\equiv0\bmod1$。这些数据只证明中心不生成全群，不足以由这条判据推出全群非循环：抽象循环群 $\mathbb Z/25$ 也有阶五元素，并且例如标准配对 $xy/25$ 中元素五的自配对为一模一即零。其实本例恰有两条臂，整个星形图是线性链，按从一条臂末端到另一端的顺序写作 $(3,2,2,3,2)$，负连分数为 $25/11$。由第四十二章的链结论，实际整个群确为 $\mathbb Z/25$，首端生成元自配对 $11/25$。这额外使用了线性链的完整整关系，而非中心类阶的单独数据。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

**解 44.1。** 分子矩阵 $\begin{pmatrix}0&1\\1&0\end{pmatrix}$ 行列式负一，是模八的单位，故非退化。任何向量 $(m,n)$ 自配对分子为 $2mn$，总是偶数。若可逆基变换后对角化，因非退化要求每个对角分子是模八单位，即都为奇数；但新基向量也来自原群，不可能有奇数自配对分子，故矛盾。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

**解 44.2。** $e_1$ 的自配对分子三为奇数，故循环块非退化。令 $f=e_2-6e_1$，其与 $e_1$ 配对分子 $2-6\cdot3=-16\equiv0\bmod8$。自配对分子 $1-12\cdot2+36\cdot3=85\equiv5\bmod8$。两个向量基变换矩阵行列式一，故得到正交循环块 $\langle3/8\rangle\perp\langle5/8\rangle$。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

**解 44.3。** 取 $h=f-2e$，它为阶二、与 $e$ 正交，因为 $b(e,h)=1/2-2(1/4)=0$。自配对为 $b(h,h)=1/2-4(1/2)+4(1/4)=-1/2\equiv1/2$。$e,h$ 仍生成全群且阶分别四、二，故全配对为 $\langle1/4\rangle\perp\langle1/2\rangle$，两块均非退化，所以全体非退化。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

**解 44.4。** 对非零向量，设两坐标共同含的最高二幂为 $2^s$，由第 44.4 节计算，自配对为零当且仅当 $1+2s\ge4$，即 $s\ge2$。故集合恰为 $4A$，每个坐标是 $0,4,8,12$ 之一，共十六个向量。任意两向量都各含共同因子四，所以其配对分子至少含因子十六，而分母为十六，配对为零模整数。因此在这个具体例中它确是各向同性子群（甚至阶为 $\sqrt{|A|}$）。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

**解 44.5。** $E_2$ 中 $(1,0)$ 为阶四、自配对零。$F_2$ 中任意阶四向量至少一坐标奇，$m^2+mn+n^2$ 奇，故自配对 $2(m^2+mn+n^2)/4$ 恰等于 $1/2\bmod\mathbb Z$，不为零。若有配对同构，就需把前者的该向量映为后者具有相同阶与自配对的向量，不可能。二者底层群都为 $(\mathbb Z/4)^2$、阶十六，群阶只记录元素总数量，完全漏掉了此差异。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

**解 45.1。** 对阶十六的生成元 $e$，令 $M=\langle4e\rangle$，其阶四，自配对 $b(4e,4e)=16\cdot3/16=3$，在 $\mathbb Q/\mathbb Z$ 为零，所以 $M$ 各向同性且阶的平方为十六，故为代谢子群。改用阶八的循环群，八不是平方数，代谢子群阶的平方不可能为八，故不代谢。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

**解 45.2。** $k=3=2\cdot1+1$，取 $M=\langle2e,4f\rangle$。两个生成元阶为四、二，分别沿两个坐标独立，故子群阶八。自配对 $b(2e,2e)=4\cdot2/8=1$、$b(4f,4f)=16\cdot2/8=4$，交叉配对 $b(2e,4f)=8\cdot1/8=1$，均为整数，故在 $\mathbb Q/\mathbb Z$ 中零。各向同性子群阶平方 $64$ 等于全群阶，所以是代谢子群。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

**解 45.3。** 取秩一块生成元 $e,f$，$m=1,n=2$，令 $a=4e$、$b_0=8f$、$z=2e+4f$。$a,b_0$ 分别有阶二、四，合成子群阶八；$2z=a+b_0$ 而 $z$ 不属于其内，故整个 $M$ 阶十六。自配对为 $3\cdot4/8+5\cdot16/32=(3+5)/2=4$，为零模整数。与 $a,b_0$ 的配对分别为三、五，亦模整数零；较深两生成元的自配对均为整数。从而 $M$ 各向同性，且阶的平方为 $256=8\cdot32$，故代谢。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

**解 45.4。** 群阶为 $2^{3+2+2+1}=2^8=16^2$，故定理 45.1 直接保证代谢。这一结论不需要对角化；充分性的证明允许偶对角二阶块，并已经证明这类块全部代谢，余下奇指数循环块按偶数个两两组合即可。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

**解 45.5。** 若有有理同调四球填充，则第四十一章要求整个挠链环配对代谢，因不同主分量正交且代谢子群可分成各主部分，特别需要二主配对代谢。但二主群阶 $2^5$ 非平方，由定理 45.1 不可能。若改成 $2^6$，二主群阶平方，其对称双线性代谢条件自动满足；奇主分量尚需独立判断，即便整个配对代谢，第四十一章也只给必要条件，并未给出填充存在定理。因此不能得出确有填充。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

**解 46.1。** 由循环块公式，所有细化是 $q(x)=3x^2/16$ 及 $q'(x)=11x^2/16$，两者差 $x^2/2=x/2\bmod1$，恰是唯一非零二阶字符。此处 $r=3$ 为奇，两种分子模四都为三，故由 (46.7) 两个 Gauss 和都是 $\zeta_8^{-1}$。由 (46.5) 亦可核对：对应平移 $t=4$，$q(4)=3$ 模一为零，故相位不变。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

**解 46.2。** 四种细化为 $q_{a,c}(x,y)=(ax^2+xy+cy^2)/2$，其中 $a,c\in\{0,1\}$。它们的差遍历全体二阶字符；极化恒为 $E_1$。当 $a=c=1$ 时，三个非零元素的二次值均为 $1/2$，未规范和 $1-3=-2$，除以二得负一。其他三种分别有一个非零元素的值为 $1/2$（另两个为零），和为二，规范化后一。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

**解 46.3。** $r=3$ 奇且两个对角二次系数均奇，由 (46.8) 有 Gauss 和为负一，即 $\beta=4$ 模八。改为 $r=4$ 偶，规范 Gauss 和为正一，即 $\beta=0$。尽管两个底层双线性配对都具有偶对角和奇交叉项，二次相位却不同。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

**解 46.4。** 有 $G(-q)=\overline{G(q)}$，因此八次单位根的指数变成其负值，$\beta(-q)=-\beta(q)\bmod8$。在 $A\oplus A$ 上取对角子群 $M=\{(x,x):x\in A\}$。元素的二次值 $q(x)-q(x)=0$。若 $(a,b)\in M^\perp$，则对任意 $x$ 有 $b_q(a,x)-b_q(b,x)=0$，由非退化性得 $a=b$，其中 $b_q$ 表示原极化配对。所以 $M^\perp=M$，为二次代谢子群。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

**解 46.5。** 由阶数，双线性代谢子必须为阶四子群 $M=\langle4\rangle$，此子群中任意 $4j,4k$ 的配对为整数 $jk$，且阶是根号十六，所以确为双线性代谢子。但 $q(4)=16/32=1/2$，该唯一阶四子群不是二次各向同性，故没有二次代谢子。循环块 $r=4$ 为偶、分子一，(46.7) 给 $G(q)=\zeta_8\ne1$，验证 Gauss 障碍。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

**解 47.1。** 判别群为 $(\mathbb Z/2)^2$，$q_B(x,y)=x^2/4-y^2/4$。普通和分解成 $(1+i)(1-i)=2$，除以 $\sqrt4=2$ 得一。签名为一正一负，故 $\sigma(B)=0$，右侧亦一。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

**解 47.2。** $D_B=\mathbb Z/8$，$q_B(x)=-x^2/16$，故边界细化为 $+x^2/16$。取 $r=3$ 奇、$a=1$，(46.7) 给 $G(q_{\partial,B})=\zeta_8$。而矩阵签名为负一，(47.10) 给 $e^{-\pi i(-1)/4}=\zeta_8$，完全吻合。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

**解 47.3。** 取 $B=[3]$，判别群为 $\mathbb Z/3$，尝试 $q_B(x)=x^2/6$。代表零与三属于同一类，前者二次值零，后者 $9/6=3/2$ 模一为 $1/2$，故不良定义。失效的正是代表改变增量中的 $\frac12 z^{\mathsf T}Bz$ 为整数这一点；对于 $z=1$ 它不是整数。奇阶配对本身仍可通过奇主分量中二的逆元定义齐次细化，但不能直接套用此偶矩阵的半平方公式。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

**解 47.4。** $B\mathbb Z^2=2\mathbb Z^2$，判别群为 $(\mathbb Z/2)^2$，逆矩阵为 $\begin{pmatrix}0&1/2\\1/2&0\end{pmatrix}$，故 $q_B(x,y)=xy/2$。子群 $M=\langle(1,0)\rangle$ 满足 $q_B|_M=0$；与它正交恰要求 $y=0$，故 $M=M^\perp$。由字符相消 Gauss 和为一，而矩阵特征值正二和负二，签名零模八，符合定理。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

**解 47.5。** 该循环细化 $r=2$ 为偶、分子三，(46.7) 给 $G(q)=\zeta_8^3$。若 $q=q_B$，由 (47.9) 得 $\sigma(B)\equiv3\bmod8$。若实际指定的是 $q_{\partial,B}$，(47.10) 给 $\zeta_8^{-\sigma(B)}=\zeta_8^3$，故 $\sigma(B)\equiv-3\equiv5\bmod8$。区分符号取决于配对来自判别矩阵还是边界取向。

</div>
