# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解**　求导得 $\gamma'(t)=(1,2t)$。记 $w(t)=\sqrt{1+4t^2}$，则速率为 $w(t)>0$，单位切向为
$$
T_\gamma(t)=\frac{(1,2t)}{\sqrt{1+4t^2}}.
$$
弧长函数为
$$
S(t)=\frac{t}{2}\sqrt{1+4t^2}
+\frac14\ln\bigl(2t+\sqrt{1+4t^2}\bigr).
$$
为验证该式，先注意 $w(t)>|2t|$，所以对数有定义。由 $w'(t)=4t/w(t)$，有
$$
\frac{d}{dt}\ln(2t+w(t))
=\frac{2+4t/w(t)}{2t+w(t)}=\frac{2}{w(t)}.
$$
于是所给表达式的导数为 $w(t)/2+2t^2/w(t)+1/(2w(t))=w(t)$，且在 $t=0$ 时取值为零，故它正是 $\int_0^t w(u)\,du$。

由于 $w$ 是偶函数，
$$
L_\gamma[-1,1]=2S(1)=\sqrt{5}+\frac12\ln(2+\sqrt{5}).
$$
另外，$w(t)\ge1$，所以 $t\ge0$ 时 $S(t)\ge t$，$t\le0$ 时 $S(t)\le t$（此时积分反向）。故 $S$ 在两端分别趋于 $+\infty$ 和 $-\infty$；由连续性，$S(\mathbb R)=\mathbb R$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解**　速度向量为 $(-t^{-2},0)$，速率为 $t^{-2}$，故
$$
S(t)=\int_1^t u^{-2}\,du=1-\frac1t.
$$
它在 $t=1$ 处取到 $0$，严格递增，并在 $t\to+\infty$ 时趋于 $1$。由于每个有限的 $t$ 都满足 $1/t>0$，由连续性可知新区间恰为 $[0,1)$。解得 $t=1/(1-s)$，于是
$$
\widehat\gamma(s)=(1-s,0),\qquad 0\le s<1.
$$
其速度向量为 $(-1,0)$，速率为 $1$。对 $1\le a\le b$，有 $L_\gamma[a,b]=1/a-1/b\le1$；令 $a=1$、$b\to+\infty$，该长度趋于 $1$。因此全长为 $1$，但新参数区间不包含端点 $1$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解**　由 $S'=v_\gamma>0$ 和链式法则，
$$
v_{\gamma\circ\phi}(u)
=v_\gamma(\phi(u))|\phi'(u)|
=\bigl|(S\circ\phi)'(u)\bigr|.
$$
若速率恒为 $1$，则连续函数 $(S\circ\phi)'$ 只取 $1$ 与 $-1$。由介值定理，它在区间 $J$ 上只能取其中一个值，记作 $\varepsilon$。于是 $S\circ\phi-\varepsilon u$ 的导数恒为零。在 $J$ 的任意两点之间用中值定理，得知该函数恒为某个常数 $c$。反过来，若 $S\circ\phi$ 具有所给形式，其导数的绝对值为 $1$，由上式可知换参后的速率恒为 $1$。

若原曲线也已经是单位速率，选定零点 $t_0$ 后就有 $S(t)=t-t_0$。此时上式给出 $\phi(u)=\varepsilon u+(c+t_0)$，也就是平移，或反向再平移。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解**　速度向量是 $(2t,3t^2)$，所以速率是 $|t|\sqrt{4+9t^2}$。令
$$
F(r)=\frac{(4+9r^2)^{3/2}-8}{27},\qquad r\ge0.
$$
因为 $F(0)=0$ 且 $F'(r)=r\sqrt{4+9r^2}$，所以 $S(t)=F(t)$（$t\ge0$）。速率是偶函数，故 $S(t)=-F(-t)$（$t<0$）。整段弧长为
$$
S(1)-S(-1)=2F(1)=\frac{2(13\sqrt{13}-8)}{27}.
$$
任给 $-1\le a<b\le1$，开区间 $(a,b)$ 中总有一个非零点。速率在该点为正，由连续性在它附近的一个小段上也有正的下界。因此 $S(b)-S(a)=\int_a^b v_\gamma(t)\,dt>0$，即 $S$ 严格递增。

令 $s=S(t)\ne0$。由 $|s|=\int_0^{|t|}r\sqrt{4+9r^2}\,dr$，估计根号的上下界可得
$$
t^2\le |s|\le \frac{\sqrt{4+9t^2}}2\,t^2 .
$$
当 $s\to0$ 时，第一条不等式给出 $t\to0$，两条合起来给出 $t^2/|s|\to1$。由于 $s$ 与 $t$ 同号，差商
$$
\frac{\eta(s)-\eta(0)}{s}=\left(\frac{t^2}{s},\frac{t^3}{s}\right)
$$
在 $s\to0^+$ 时趋于 $(1,0)$，在 $s\to0^-$ 时趋于 $(-1,0)$：第一坐标由 $s$ 的符号决定，第二坐标是第一坐标再乘以趋于零的 $t$。左右导数不同，故 $\eta$ 在零点不可微。这个例子里，累积路程虽然能区分所有旧参数，却不能把尖点处的行程变成可微曲线。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解**　记 $D=\gamma(b)-\gamma(a)$。若 $D=0$，因为速率连续且在 $[a,b]$ 上处处为正，$L_\gamma[a,b]>0=\|D\|$。若 $D\ne0$，取 $e=D/\|D\|$。由微积分基本定理及内积不等式，
$$
\|D\|=\langle e,D\rangle
=\int_a^b\langle e,\gamma'(t)\rangle\,dt
\le\int_a^b v_\gamma(t)\,dt=L_\gamma[a,b].
$$
若等号成立，则连续的非负函数 $v_\gamma(t)-\langle e,\gamma'(t)\rangle$ 的积分为零。它必须处处为零：若某点取正值，连续性会使它在附近一段正长度的区间上有正的下界。除以 $v_\gamma(t)>0$ 得 $\langle e,T_\gamma(t)\rangle=1$。两者都是单位向量，故
$$
\|T_\gamma(t)-e\|^2=2-2\langle e,T_\gamma(t)\rangle=0,
$$
也就是 $T_\gamma(t)$ 恒等于 $e$。

反过来，若 $T_\gamma(t)$ 恒等于某个单位向量 $e_0$，则 $\gamma'(t)=v_\gamma(t)e_0$。积分得 $D=e_0 L_\gamma[a,b]$，两边取范数即得等号。此时曲线为沿固定方向的线段参数化。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。**　横坐标 $\varphi(t,t^2)=t$ 是平面投影的限制，连续；其逆 $t\mapsto(t,t^2)$ 也连续。因此 $\varphi$ 是到 $\mathbb R$ 的全局图。抛物线作为平面的子空间是 Hausdorff、第二可数的，故此图生成一个一维光滑结构。

参数化 $\gamma(t)=(t,t^2)$ 光滑且 $\gamma'(t)=(1,2t)$ 处处非零。带符号的弧长读数是 $\sigma\circ\varphi$，其中
$$
\sigma(t)=\int_0^t\sqrt{1+4\tau^2}\,d\tau,\qquad
\sigma'(t)=\sqrt{1+4t^2}\ge 1.
$$
因此 $\sigma$ 光滑且严格递增。对 $t\ge 0$ 有 $\sigma(t)\ge t$，对 $t\le 0$ 有 $\sigma(t)\le t$。由介值定理，$\sigma$ 的值域是整条实轴。导数处处非零，所以一元反函数定理保证 $\sigma^{-1}$ 光滑。新读数是到 $\mathbb R$ 的同胚，与横坐标之间的两次变换恰为 $\sigma$ 和 $\sigma^{-1}$，故相容。

纵坐标在横坐标图中的表示是 $t\mapsto t^2$，因而光滑。但任何包含顶点的开邻域，其横坐标像都包含一对足够小的相反数 $a,-a$，其中 $a>0$。这两点纵坐标相同，所以纵坐标不能在顶点附近成为坐标图。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。**　$a$ 与 $b$ 在正半轴上的变换是恒等映射。$b$ 与 $c$ 的变换是正半轴上的 $t\mapsto t^3$ 及其逆；在这里导数 $3t^2>0$，故逆函数也光滑。这两对都相容。

然而，$a$ 与 $c$ 在整个实轴上的逆转移映射为 $s\mapsto\sqrt[3]{s}$。它在 $0$ 处的右差商为 $s^{-2/3}$（$s>0$），不存在有限极限，故在 $0$ 不可微。$a,c$ 不相容。中间图 $b$ 仅覆盖两者交叠域的一部分，不能据此判定原点附近的相容性。

把两个结构分别记作 $M_a,M_c$。从 $M_a$ 到 $M_c$ 的恒等映射，在图 $a$ 和 $c$ 中的表示是 $t\mapsto t^3$，故光滑。从 $M_c$ 到 $M_a$ 的恒等映射，在图 $c$ 和 $a$ 中的表示是 $s\mapsto\sqrt[3]{s}$，故不光滑。两个底空间的拓扑相同，但光滑结构不同。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。**　$R$ 是平面线性映射的限制，保持 $x^2+y^2$，所以给出圆到自身的连续映射。由 $u^{-1}$ 的公式，
$$
R(u^{-1}(t))=\left(\frac{1-t^2}{1+t^2},\,\frac{2t}{1+t^2}\right).
$$
这个点的纵坐标等于 $1$ 当且仅当 $(t-1)^2=0$。因此 $u\circ R\circ u^{-1}$ 的定义域为 $\mathbb R\setminus\{1\}$，且
$$
(u\circ R\circ u^{-1})(t)=\frac{1-t^2}{(1-t)^2}
=\frac{1+t}{1-t}\qquad (t\ne 1).
$$
该式在其定义域上光滑。对于 $t=1$ 对应的源点，$R$ 的值是北极 $N$。在目标改用 $v$，得到
$$
(v\circ R\circ u^{-1})(t)=\frac{1-t^2}{(1+t)^2}
=\frac{1-t}{1+t}\qquad (t\ne -1),
$$
定义域包含 $t=1$，且公式在那里光滑。

还须检查源图 $u$ 漏掉的点 $N$。在源改用 $v$，此时 $N$ 的读数是 $s=0$，而 $R(N)=(-1,0)$ 可以用目标图 $u$。代入 $v^{-1}(s)$ 得
$$
(u\circ R\circ v^{-1})(s)=\frac{s^2-1}{(1-s)^2}
=\frac{s+1}{s-1}\qquad (s\ne 1).
$$
这个表示在 $s=0$ 附近光滑。至此每个源点附近都有一对图给出光滑表示，所以 $R$ 光滑。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。**　若 $p$ 不在原点，可在平面中取一个以 $p$ 为中心且不碰到另一条轴的开球。它与 $Y$ 的交集是一段开线段，在所在的轴上取对应分量作为坐标，就得到一张图。

设原点有一张图 $(U,\varphi)$。在 $\varphi(U)$ 中取一个含 $\varphi(0)$ 的开区间，记其逆像为 $W$。删去原点后，$W$ 应当同胚于删去一个内点的开区间，因而是两个非空连通部分的并。

然而，$Y$ 去掉原点后分成四条半轴。每条半轴在去点后的空间中都是开集，因为它可由 $x>0$、$x<0$、$y>0$、$y<0$ 之一截出；其补集是其余三条半轴之并，也开。因此一个连通子集不能同时遇到两条半轴。又因为 $W$ 是原点在 $Y$ 中的开邻域，它包含某个以原点为中心的平面开球与 $Y$ 的交集，所以 $W\setminus\{0\}$ 遇到全部四条半轴。两个连通部分不可能覆盖它，得到矛盾。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。**　若 $X$ 有可数基，则对每个包含在某个覆盖成员里的非空基元素，选取一个包含它的覆盖成员。选出的成员至多可数，且覆盖 $X$：任一点先落在某个覆盖成员里，再落在一个包含于该成员的基元素里，于是它也落在为此基元素选出的成员中。

反过来，若有至多可数的子覆盖，则每个成员都同胚于欧氏开集，因而各有可数基。把这些基合在一起得到至多可数的一族开集；它们在 $X$ 中开，是因为覆盖成员本身开。对任意开集 $W\subset X$ 和 $p\in W$，选一个含 $p$ 的子覆盖成员 $U$，再在 $U$ 的基中选一个含 $p$ 且包含于 $W\cap U$ 的基元素。这证明合并后的族是 $X$ 的基。

对题中的 $I\times\mathbb R$，各条直线 $\{i\}\times\mathbb R$ 都是开集，第二分量投影给出到 $\mathbb R$ 的同胚。不同直线不交，故这些图相容。不同直线上的两点可用各自的直线分开，同一直线上的不同点可用不相交的开区间分开，故空间是 Hausdorff 的。然而由所有直线组成的开覆盖没有至多可数的子覆盖，因为每条直线上的点只属于一个覆盖成员。由刚证明的判据，空间不是第二可数的，因而不是一维光滑流形。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 取含 $p$ 的图 $\varphi$。因为 $h(0)=0$ 且 $h$ 连续，$\varphi\circ\gamma\circ h$ 可在 $0$ 附近写成 $(\varphi\circ\gamma)\circ h$。由链式法则，
$$
(\varphi\circ\gamma\circ h)'(0)=h'(0)(\varphi\circ\gamma)'(0).
$$
坐标识别 $C_{\varphi,p}$ 是线性双射，所以 $[\gamma\circ h]=h'(0)[\gamma]$。两条曲线等价当且仅当 $(h'(0)-1)[\gamma]=0$，即 $[\gamma]=0$ 或 $h'(0)=1$。在零向量情形，不对 $h'(0)$ 作额外要求。

对 $\gamma(t)=(t,t^2)$，标准坐标中的原速度是 $(1,0)$。三个 $h$ 的导数在 $0$ 分别是 $1,-1,0$，所以重参数化后的速度依次为 $(1,0),(-1,0),(0,0)$，只有第一条与原曲线等价。最后一条曲线是 $(t^3,t^6)$，并非常值，却代表零向量。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 在 $x$ 坐标中，两条曲线分别写成 $t$ 和 $2t$，速度为 $1$ 和 $2$，并不相等。在 $y$ 坐标中，它们分别写成 $t^3$ 和 $8t^3$，速度同为 $0$。

$y\circ x^{-1}$ 是光滑的立方函数，但 $x\circ y^{-1}$ 为立方根函数，其在 $0$ 处的差商为 $\sqrt[3]{z}/z=|z|^{-2/3}$（$z\ne0$），不存在有限极限。因此逆转移不可微，两图不能同属一套光滑图册。立方函数在 $0$ 处的导数为零，可将原本不同的速度变为零；故只检验正向转移的光滑性不足以保证切向量定义的坐标无关性。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 若 $p=(x,y)\in S^1$，则 $(x^2-y^2)^2+(2xy)^2=(x^2+y^2)^2=1$，所以 $F(p)\in S^1$。写 $p=(\cos\alpha,\sin\alpha)$，则 $F(p)=(\cos 2\alpha,\sin 2\alpha)$。对 $|t|<\pi/4$，倍角公式给出
$$
F(\rho_p(t))=(\cos(2\alpha+2t),\sin(2\alpha+2t))=\rho_{F(p)}(2t).
$$
因此以 $\theta_p$ 为源图、$\theta_{F(p)}$ 为目标图，$F$ 在 $p$ 附近写成 $t\mapsto 2t$。$F$ 由平面多项式映射限制而来，连续；上述局部表达在每点都光滑，所以 $F$ 光滑。源向量 $aJp$ 的角度分量是 $a$，像向量的角度分量是 $2a$，因而在平面识别下
$$
dF_p(aJp)=2aJF(p).
$$

高度函数 $h$ 是包含映射与第二坐标投影的复合，所以光滑，且 $dh_q(bJq)=bq_1$，其中 $q_1$ 是 $q$ 的第一坐标。链式法则于是给出
$$
d(h\circ F)_p(aJp)=2a(x^2-y^2).
$$
这是零映射当且仅当 $x^2=y^2$。结合 $x^2+y^2=1$，得到四个点 $(\pm1/\sqrt{2},\pm1/\sqrt{2})$，两个符号独立选取。

在任一这样的 $p$，有 $F(p)=(0,\pm1)$，故 $(h\circ F)(\rho_p(t))=\pm\cos(2t)$。它在任何含 $0$ 的开区间上都不是常值，所以微分在该点为零，并不意味着函数在该点附近为常值。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 例题 3.5 证明了 $d\iota_p$ 把 $T_pS^1$ 线性地识别为 $\mathbb R Jp$，而 $Jp$ 非零。因此固定 $p$ 时，每个 $a$ 恰好给出一个 $v$，每个 $v$ 也恰好来自一个 $a$。$\Lambda$ 保持基点，所以它是双射。

固定一张角度图 $\theta_{p_0}$。若 $q=\rho_{p_0}(t)$，则
$$
\rho_{p_0}'(t)=-(\sin t)p_0+(\cos t)Jp_0=Jq.
$$
故对任何 $v\in T_qS^1$，都有 $d\iota_q(v)=C_{\theta_{p_0},q}(v)Jq$。当 $\Lambda(q,a)=(q,v)$ 时，比较 $Jq$ 的系数得到 $C_{\theta_{p_0},q}(v)=a$。因此在乘积图与对应的切丛图中，$\Lambda$ 写成 $(t,a)\mapsto(t,a)$，其逆也一样。这样的图覆盖两侧，故 $\Lambda$ 与 $\Lambda^{-1}$ 都光滑。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 在任意 $p\in M$ 附近取图 $\varphi:U\to\varphi(U)$，在 $F(p)$ 附近取图 $\psi:W\to\psi(W)$，缩小 $U$ 使 $F(U)\subset W$。记 $f=\psi\circ F\circ\varphi^{-1}$。在相应的切丛图里，$TF$ 的坐标式是
$$
(x,a)\longmapsto\bigl(f(x),Df_xa\bigr).
$$
第一项是像点的坐标；第二项来自微分的坐标公式。由于 $f$ 光滑，$Df_x$ 的各项是光滑函数，$Df_xa$ 的每个分量都是这些函数与 $a$ 的分量相乘再求和所得，故坐标式光滑。这样的源图覆盖 $TM$，所以 $TF$ 光滑。

对任意 $(p,v)\in TM$，
$$
(TG\circ TF)(p,v)
=\bigl(G(F(p)),dG_{F(p)}(dF_p(v))\bigr)
=\bigl((G\circ F)(p),d(G\circ F)_p(v)\bigr).
$$
第二个等号是链式法则，最后一项正是 $T(G\circ F)(p,v)$。恒等映射的微分是恒等映射，所以 $T(\operatorname{id}_M)=\operatorname{id}_{TM}$。若 $F$ 是微分同胚，对 $F^{-1}\circ F$ 和 $F\circ F^{-1}$ 使用刚证得的复合公式，就得到 $(TF)^{-1}=T(F^{-1})$。由于 $F^{-1}$ 光滑，同一个局部坐标计算说明 $T(F^{-1})$ 光滑。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1**　逆变换是 $x=u,\ y=v-u^2$，两组坐标之间的变换及其逆都光滑。由命题 4.4，
$$
dx=du,\qquad dy=dv-2u\,du.
$$
代入得
$$
\omega=(v-u^2)\,du+2u(dv-2u\,du)
=(v-5u^2)\,du+2u\,dv.
$$

在 $(x,y)$ 坐标中，按命题 4.2，$(dx)_p(w)=2$，$(dy)_p(w)=-1$。所以 $\omega_p(w)=2\cdot 2+2\cdot 1\cdot(-1)=2$。

在 $(u,v)$ 坐标中，$p$ 的坐标为 $(1,3)$。由命题 4.6，$du=dx$，$dv=dy+2x\,dx$，故 $(du)_p(w)=2$，$(dv)_p(w)=-1+2\cdot1\cdot2=3$。代入新表达式，得 $\omega_p(w)=(3-5)\cdot2+2\cdot1\cdot3=2$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2**　由命题 4.8 的坐标式和命题 4.6，
$$
\begin{aligned}
F^*(A\,dx+B\,dy)
&=(A\circ F)\,ds+(B\circ F)\,d(s^2)\\
&=\bigl(A(s,s^2)+2sB(s,s^2)\bigr)\,ds.
\end{aligned}
$$
由于 $ds$ 对第一个坐标基向量的读数为 $1$（命题 4.2），拉回恒为零当且仅当对每个 $s\in\mathbb R$ 都有 $A(s,s^2)+2sB(s,s^2)=0$。

取 $g(x,y)=y-x^2$。由命题 4.6，$dg=dy-2x\,dx$，它在每一点对 $\frac{\partial}{\partial y}$ 的读数都是 $1$，所以处处非零。但 $g\circ F(s,t)=s^2-s^2=0$，而命题 4.8 给出 $F^*(dg)=d(g\circ F)=0$。拉回检验的不是 $dg$ 对目标切空间中所有速度的读数，而只是对 $dF$ 送来的速度的读数。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3**　令 $h(u)=\omega_{\gamma(u)}(\gamma'(u))$。由定义 4.10 后的坐标表达，$h$ 在 $J$ 上连续。令 $H(u)=\int_a^u h(r)\,dr$，其中 $u<a$ 时按有向区间积分理解。由一元微积分基本定理，$H'(u)=h(u)$。

在包含 $\gamma(\phi(t))$ 的坐标图中应用普通链式法则，再用坐标导数表示速度，得到
$$
(\gamma\circ\phi)'(t)=\phi'(t)\gamma'(\phi(t)).
$$
由余切向量的线性性，复合曲线的读数是 $\phi'(t)h(\phi(t))=(H\circ\phi)'(t)$。因此按定义 4.10，
$$
\int_{\gamma\circ\phi}\omega
=H(\phi(d))-H(\phi(c)).
$$
在第一组端点条件下，这是 $H(b)-H(a)=\int_{\gamma|_{[a,b]}}\omega$；端点交换后，它是该积分的相反数。证明不需要 $\phi$ 有逆，即使 $\phi'$ 在某些点或某段上为零，公式仍成立。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4**　从 $(0,0)$ 到任意点 $(r,s)$，比较两条两段折线。先横后竖时，两段写作 $(tr,0)$、$(r,ts)$；先竖后横时，两段写作 $(0,ts)$、$(tr,s)$。这里每段用自己的局部参数 $0\le t\le1$。按定义 4.10，第一条的积分是 $rP(0)+sQ(r)$，第二条是 $sQ(0)+rP(s)$。这些计算也适用于 $r$ 或 $s$ 为负或为零的情形，因为导数保留符号，常值段的速度为零。

若积分只依赖端点，则对所有 $r,s\in\mathbb R$，
$$
r\bigl(P(s)-P(0)\bigr)=s\bigl(Q(r)-Q(0)\bigr).
$$
取 $r=1$，得 $P(s)=P(0)+ks$，其中 $k=Q(1)-Q(0)$。再取 $s=1$，得 $Q(r)=Q(0)+kr$。必要条件是 $P,Q$ 都是仿射函数，且斜率相同。

反过来，在这个条件下，令 $f(x,y)=P(0)x+Q(0)y+kxy$。由命题 4.6，
$$
df=(P(0)+ky)\,dx+(Q(0)+kx)\,dy=\omega.
$$
命题 4.11 保证积分只由端点决定，故该条件也是充分的，$f$ 就是一个原函数。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5**　任取圆上一点 $(\cos t_0,\sin t_0)$。例 4.9 给出的开半圆包含这个点，且在其上 $\beta=d\theta$，所以 $\theta$ 是该点附近的原函数。

记 $\iota\circ\gamma_k(t)=(X(t),Y(t))$。由定义 4.7 和前文“微分与切丛”中微分的曲线描述，$\beta$ 对 $\gamma_k'(t)$ 的读数为 $X(t)Y'(t)-Y(t)X'(t)$。代入三角函数得
$$
X(t)Y'(t)-Y(t)X'(t)
=2\pi k\bigl(\cos^2(2\pi kt)+\sin^2(2\pi kt)\bigr)=2\pi k.
$$
由定义 4.10，$\int_{\gamma_k}\beta=2\pi k$，其中 $k=0$ 对应常值曲线。取 $k=1$，曲线的起点和终点都是 $(1,0)$，但积分为 $2\pi$。若全圆上有原函数，命题 4.11 将迫使这个积分为零。因此 $\beta$ 没有全圆上的原函数。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 由定义 5.2，楔积对两个协向量分别线性，且 $dy\wedge dy=0$，因此
$$
\alpha\wedge\beta=dx\wedge dy+dx\wedge dz+2\,dy\wedge dz.
$$
在给定的向量上，$\alpha(u)=1$、$\beta(v)=2$、$\alpha(v)=2$、$\beta(u)=1$，故
$$
(\alpha\wedge\beta)(u,v)=1\cdot 2-2\cdot 1=0.
$$
取值为零仅说明该楔积在给定向量组上消失；例如它在前两个坐标基向量上的取值为 $1$，故不是零形式。

若 $\lambda,\mu$ 线性相关，则或者 $\lambda=0$，或者 $\mu$ 是 $\lambda$ 的标量倍；两种情形下，定义 5.2 都给出 $\lambda\wedge\mu=0$。反过来，设 $\lambda\wedge\mu=0$。若 $\lambda=0$，两者已经线性相关；若 $\lambda\ne 0$，可取一个向量 $w$，使 $\lambda(w)=1$（选取一个 $\lambda$ 值非零的向量再缩放）。对任意 $v\in V$，
$$
0=(\lambda\wedge\mu)(w,v)=\mu(v)-\lambda(v)\mu(w).
$$
故 $\mu=\mu(w)\lambda$，两者线性相关。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 坐标变换有逆映射 $x=u$、$y=-e^{-u}v$。正、逆映射都是整个平面上的光滑映射，所以 $(u,v)$ 是一套光滑坐标。

在 $(x,y)$ 中，由例题 5.8，
$$
d\omega=(2x-1)\,dx\wedge dy.
$$
在 $(u,v)$ 中，由函数微分的坐标式，
$$
dx=du,\qquad dy=e^{-u}v\,du-e^{-u}\,dv.
$$
故 $\omega=e^{-u}v(u^2-1)\,du-u^2e^{-u}\,dv$。对这两个系数使用同一平面公式，得到
$$
\begin{aligned}
d\omega
&=\bigl(\partial_u(-u^2e^{-u})-\partial_v(e^{-u}v(u^2-1))\bigr)\,du\wedge dv\\
&=(1-2u)e^{-u}\,du\wedge dv.
\end{aligned}
$$
又因 $du=dx$、$dv=-e^x y\,dx-e^x\,dy$，由定义 5.2 得 $du\wedge dv=-e^x\,dx\wedge dy$。将 $u=x$ 代回，便得到 $(2x-1)\,dx\wedge dy$，与第一种计算一致。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 按定义 5.6 对三个系数求导，并保留楔积的次序：
$$
d\eta_c=dx\wedge dy\wedge dz
       +dy\wedge dz\wedge dx
       +c\,dz\wedge dx\wedge dy.
$$
后两个楔积各经两次交换可按 $dx\wedge dy\wedge dz$ 的次序排列。由定义 5.4，二者均与第一项中的楔积同号，故 $d\eta_c=(2+c)\,dx\wedge dy\wedge dz$。

若在某个非空开集上有 $d\xi=\eta_c$，且 $\xi$ 光滑，则命题 5.9 要求 $d\eta_c$ 在该开集上为零。由于 $dx\wedge dy\wedge dz$ 在每一点的坐标切基上取 $1$，必有 $c=-2$。对 $c=-2$，取整个 $\mathbb R^3$ 上的光滑一形式 $\xi=yz\,dx-xz\,dy$。由定义 5.6，
$$
\begin{aligned}
d\xi
&=(z\,dy+y\,dz)\wedge dx-(z\,dx+x\,dz)\wedge dy\\
&=x\,dy\wedge dz+y\,dz\wedge dx-2z\,dx\wedge dy
=\eta_{-2}.
\end{aligned}
$$
因此只有 $c=-2$ 时可以在全空间上找到所求一形式；其余 $c$ 即使把定义域缩小到非空开集也不行。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** $F$ 在两条坐标轴上都为零，所以原点处的两个一阶偏导都是零。在原点之外，商法则给出
$$
F_x=\frac{x^2y(x^2+3y^2)}{(x^2+y^2)^2},\qquad
F_y=\frac{x^3(x^2-y^2)}{(x^2+y^2)^2}.
$$
写 $r=\sqrt{x^2+y^2}$。由 $x^2+3y^2\le 3r^2$、$|x^2-y^2|\le r^2$，可得 $|F_x|\le 3r$、$|F_y|\le r$。所以两个偏导都连续延伸到它们在原点的值。开集上存在且连续的一阶偏导保证函数为 $C^1$，故 $F$ 是 $C^1$ 函数。

由上述公式及原点处的偏导值得 $F_x(0,y)=0$、$F_y(x,0)=x$，于是
$$
\partial_x(\partial_y F)(0,0)=1,\qquad
\partial_y(\partial_x F)(0,0)=0.
$$
若只把这两个数代入例题 5.8 中的系数差，会写出 $(dx\wedge dy)|_{(0,0)}$。但这并不是按本章定义取得的 $d(dF)$。若 $dF$ 的系数在原点的某个邻域是 $C^1$，则 $F$ 在那里是 $C^2$，两种次序的混合偏导应当相等。上面的计算说明第二次外微分所需的输入条件不成立，因而这不反驳命题 5.9。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 对每个 $(x,y)\in U$，两段积分都在 $U$ 中取值：先沿 $y=y_0$ 从 $x_0$ 到 $x$，再沿横坐标为 $x$ 的竖线从 $y_0$ 到 $y$。积分按有向区间理解，上限小于下限时取反号。由一元微积分基本定理，$f_y(x,y)=Q(x,y)$。

求 $f_x$ 时，第二段积分的上下限不随 $x$ 变化。为说明可以对被积函数求偏导，固定 $(x,y)$，取一个包含 $x$ 的小闭区间，和 $y_0,y$ 之间的闭线段作乘积，使它仍包含在 $U$ 中。$\partial_x Q$ 在这个紧矩形上一致连续。对每个 $t$ 应用一元中值定理，关于 $x$ 的差商 $\bigl(Q(x+h,t)-Q(x,t)\bigr)/h$ 一致趋于 $\partial_x Q(x,t)$：中值点离 $x$ 至多 $|h|$，这个界与 $t$ 无关。因此把差商换成偏导所造成的积分误差，至多是 $|y-y_0|$ 乘以差商与偏导的最大误差，趋于零。于是
$$
\begin{aligned}
f_x(x,y)
&=P(x,y_0)+\int_{y_0}^y \partial_x Q(x,t)\,\mathrm dt\\
&=P(x,y_0)+\int_{y_0}^y \partial_y P(x,t)\,\mathrm dt
=P(x,y).
\end{aligned}
$$
两个一阶偏导都是光滑函数，所以 $f$ 自身光滑。由一形式的微分坐标式，$df=P\,dx+Q\,dy$，且两个积分在基点都为零。

若另一个光滑函数 $g$ 满足相同条件，则 $g-f$ 的两个偏导都为零。沿上述水平线段和竖直线段分别用一元中值定理，$g-f$ 在每一段上都不变。因此它在每个 $(x,y)$ 的值等于在 $(x_0,y_0)$ 的值 $0$，故解唯一。这里用到的是：矩形包含从基点到任意点的这条两段折线，并且第二段可以随 $x$ 作小幅水平移动而仍留在区域内。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。** 按定义 6.3，四条边依次是下边向右、右边向上、上边向左、左边向下。用定义 6.1，得到
$$
\begin{aligned}
\text{下边：}\quad &\int_0^2(-x)\,dx=-2,\\
\text{右边：}\quad &\int_{-1}^1 4y\,dy=0,\\
\text{上边：}\quad &\int_2^0 x\,dx=-2,\\
\text{左边：}\quad &\int_1^{-1}0\,dy=0.
\end{aligned}
$$
因此正向边界积分为 $-4$。两个系数都是多项式，满足定理 6.5 的条件；又有 $Q_x-P_y=2xy-x$，故面积分是
$$
\int_0^2\int_{-1}^1 x(2y-1)\,dy\,dx
=\int_0^2(-2x)\,dx=-4.
$$
两种算法一致。由命题 6.2，顺时针积分为 $4$。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。** 令 $F=Q_x-P_y$，它在 $U$ 上连续。若在某一点 $p\in U$ 有 $F(p)>0$，则由连续性和 $U$ 的开性，可以在 $U$ 内选一个足够小的闭矩形 $R$，使 $p$ 是其内点，且 $F$ 在 $R$ 上处处不小于 $F(p)/2$。矩形的宽和高均为正，故
$$
\iint_R F\,dx\,dy\ \ge\ \frac{F(p)}2\iint_R 1\,dx\,dy\ >0.
$$
因为系数在包含 $R$ 的开集 $U$ 上是 $C^1$ 的，定理 6.5 使这个面积分等于正向边界积分，与假设矛盾。若 $F(p)<0$，对 $-F$ 使用同一估计，可知 $\iint_R F\,dx\,dy<0$，也矛盾。因此 $F$ 在 $U$ 上恒为零。

只知道一个矩形的积分为零并不够。取 $U=\mathbb R^2$、$\omega=x^2\,dy$，并取 $R=[-1,1]\times[0,1]$。此时 $Q_x-P_y=2x$，其在 $R$ 上的二重积分为零，因为 $\int_{-1}^1 2x\,dx=0$。定理 6.5 给出正向边界积分为零，但 $2x$ 在矩形内部并不恒为零。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。** 先沿竖直线段、再沿水平线段所得的积分为
$$
g(x,y)=\int_{y_0}^y Q(x_0,t)\,dt+\int_{x_0}^x P(s,y)\,ds.
$$
由定义 6.1 和命题 6.2，$f(x,y)-g(x,y)$ 等于沿以下闭路的一形式积分：
$$
(x_0,y_0)\longrightarrow(x,y_0)\longrightarrow(x,y)
\longrightarrow(x_0,y)\longrightarrow(x_0,y_0).
$$
若 $x\ne x_0$ 且 $y\ne y_0$，闭路围成的闭矩形包含在 $U$ 中。第一条边若向右，只有当 $y>y_0$ 时内部才在左侧；第一条边若向左，只有当 $y<y_0$ 时内部才在左侧。所以 $(x-x_0)(y-y_0)>0$ 时闭路为正向，小于零时为反向。无论哪种方向，定理 6.5 和 $Q_x-P_y=0$ 都给出积分为零；反向时再用命题 6.2。若 $x=x_0$ 或 $y=y_0$，两种走法都有一段常值段，余下的线段相同，积分仍相等。因此 $f=g$。

固定 $x$，在 $f$ 的原表达式中对积分上限 $y$ 用一元微积分基本定理，得 $f_y=Q(x,y)$。固定 $y$，对 $g$ 的表达式用同样的办法，得 $f_x=P(x,y)$。两个偏导都连续，故由多元微积分的连续偏导判据，$f$ 为 $C^1$，且 $df=P\,dx+Q\,dy$。又因为 $P,Q$ 为 $C^1$，故 $f$ 实为 $C^2$ 函数。

设 $\gamma:[u,v]\to U$ 是一条分段 $C^1$ 闭曲线。在每段内部，由链式法则，
$$
(df)_{\gamma(t)}(\gamma'(t))=\frac{d}{dt}(f\circ\gamma)(t).
$$
按定义 6.1 分段积分，每段给出 $f\circ\gamma$ 在两端的差。相邻端点的值抵消，总和是 $f(\gamma(v))-f(\gamma(u))=0$。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。** 四个闭矩形分别取为
$$
\begin{aligned}
R_{\mathrm{T}}&=[-2,2]\times[1,2],&
R_{\mathrm{B}}&=[-2,2]\times[-2,-1],\\
R_{\mathrm{L}}&=[-2,-1]\times[-1,1],&
R_{\mathrm{R}}&=[1,2]\times[-1,1].
\end{aligned}
$$
四块均按定义 6.3 取标准取向，且都包含在题设开集中。分别应用定理 6.5，再相加，面积一侧就是题设的 $\iint_S(Q_x-P_y)\,dx\,dy$。

边界一侧，先把上条的下边和下条的上边分别在 $x=-1,1$ 处切开。上条下边的两个外侧小段，分别与左、右块的上边反向；下条上边的两个外侧小段，分别与左、右块的下边反向。这四对小段按命题 6.2 抵消，理由与命题 6.8 中共同边的抵消相同。

剩余两组边。外侧各有向边的积分由区间积分可加性合并为 $\Gamma_{\mathrm{out}}$ 上的逆时针积分。孔的上、下、左、右边分别向右、向左、向上、向下，故内边界取向为顺时针，其贡献为 $-\oint_{\Gamma_{\mathrm{in}}}\omega$。将两组边界积分相加即得所证公式。论证仅使用四个闭矩形上的系数值，不要求形式在孔内有定义。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解。** 在 $U$ 上，分母 $x^2+y^2$ 不为零，故 $P=-y/(x^2+y^2)$、$Q=x/(x^2+y^2)$ 都是 $C^1$ 函数。直接求导得
$$
Q_x=\frac{y^2-x^2}{(x^2+y^2)^2},
\qquad
P_y=\frac{y^2-x^2}{(x^2+y^2)^2}.
$$
由命题 6.4，$d\omega=0$。

对 $[-1,1]^2$，四条正向边都在 $U$ 内，可以使用定义 6.1。按下、右、上、左的顺序，边积分为
$$
\int_{-1}^1\frac{dx}{1+x^2},\qquad
\int_{-1}^1\frac{dy}{1+y^2},\qquad
\int_1^{-1}\frac{-dx}{1+x^2},\qquad
\int_1^{-1}\frac{-dy}{1+y^2}.
$$
四项都等于 $[\arctan t]_{-1}^1=\pi/2$，故正向边界积分是 $2\pi$。

定理 6.5 要求系数在整个矩形上连续，而这里原点在矩形内部，形式在该点没有定义，也不能连续补值。例如 $Q(x,0)=1/x$ 在靠近原点时无界。因此不能对填满的正方形应用定理 6.5。

练习 6.4 的方框区域 $S$ 则完全包含在 $U$ 中，且 $Q_x-P_y$ 在那里处处为零。由练习 6.4 的公式，外框的逆时针积分等于内框的逆时针积分，所以沿 $[-2,2]^2$ 正向边界的积分也是 $2\pi$。若按方框区域诱导的方向同时积分两条边界，内框要顺时针走，两项之和才是零。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** 对直角分量为 $(a,b)^{\mathsf T}$ 的向量 $w$，有 $g(w,w)=a^2+(b+xa)^2$。这个值为零必须先有 $a=0$，继而有 $b=0$。把两项张量平方展开，得到直角坐标矩阵
$$
G_{(x,y)}=
\begin{pmatrix}
1+x^2 & x\\
x & 1
\end{pmatrix}.
$$
它的矩阵元光滑，矩阵对称，且刚才的计算给出了正定性。由命题 7.2，$g$ 是黎曼度量。

新坐标的逆为 $x=u$、$y=v-u^2/2$，也是光滑的。微分给出 $du=dx$、$dv=dy+x\,dx$，所以 $g=(du)^2+(dv)^2$，在 $(u,v)$ 中的矩阵为 $I_2$。给定曲线在新坐标中的表达是 $(u(t),v(t))=(t,t)$，速度分量为 $(1,1)^{\mathsf T}$。由定义 7.6，长度为 $\int_0^1\sqrt{2}\,dt=\sqrt{2}$。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 常值曲线在每个光滑片上的速度为零，所以长度为零。反过来，设长度为零。单点区间的曲线已经是常值的；否则按定义 7.6 有限分段。每个光滑片的速度大小连续且非负。若它在片上某点为正，连续性保证它在一段正长度的子区间上有正的下界，这会使总长度为正。因此每片的速度大小处处为零。度量正定，故 $\dot\gamma=0$。

在每片内部的任一点附近，取一个小参数区间，使曲线落入某个坐标域。各坐标分量的导数都为零，由一元中值定理，各坐标分量在该小区间上恒定。于是曲线在片的内部局部恒定。固定其中一个曲线值，取到这个值的参数集合和它的补集都开；片的内部是连通区间，所以曲线在整个片内恒定。连续性把该常值延到端点，并使相邻片的常值相等。因此整条曲线恒定。

换成题给的 $b$ 后，取 $\eta(t)=(0,t)$，$0\le t\le1$。它有非零速度 $\partial_y$，但沿曲线 $x=0$，所以 $b_{\eta(t)}(\dot\eta,\dot\eta)=0$。相同形式的积分为零，说明正定性不能用非负性替代。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** 在实直线的度量 $(dx)^2$ 下，速度大小就是坐标导数的绝对值。第一条曲线的长度为
$$
\int_0^1 |3s^2|\,ds=1.
$$
$\phi$ 光滑、严格递增并且满射，符合命题 7.7；$\phi'(0)=0$ 并不违反该命题的条件。

第二条曲线在 $[0,1/2]$ 上由 $0$ 单调增至 $1$，在 $[1/2,1]$ 上由 $1$ 单调减至 $0$。故其长度为
$$
\int_0^{1/2}(4-8s)\,ds+\int_{1/2}^1(8s-4)\,ds=1+1=2.
$$
$\psi$ 虽光滑且满射，但不严格单调；其重复遍历导致弧长增加，因而不满足命题 7.7 的参数条件。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 上半圆的角坐标可以取 $0<\theta<\pi$。在这个范围内，$x=R\cos\theta$ 有光滑逆 $\theta=\arccos(x/R)$，所以 $x$ 确实是上半圆的坐标，取值范围为 $(-R,R)$。用 $x$ 表示包含映射，得到
$$
x\longmapsto (x,\sqrt{R^2-x^2}),\qquad
\partial_x\longmapsto \left(1,-\frac{x}{\sqrt{R^2-x^2}}\right).
$$
按例 7.8 的度量定义，后一个向量的欧氏长度平方就是唯一的矩阵元：
$$
g_{xx}=1+\frac{x^2}{R^2-x^2}=\frac{R^2}{R^2-x^2}.
$$
沿所给短弧，$x$ 从 $0$ 增到 $R/2$。由定义 7.6，弧长为
$$
\int_0^{R/2}\frac{R}{\sqrt{R^2-x^2}}\,dx
=R\bigl(\arcsin(1/2)-\arcsin(0)\bigr)=\frac{\pi R}{6}.
$$
$x$ 不能作 $(R,0)$ 附近的坐标：在该点的角坐标 $\theta=0$ 处，$dx/d\theta=-R\sin\theta=0$，因而没有光滑的局部坐标逆。合法的角坐标在该点给出的矩阵元是 $R^2>0$。发散来自 $x$ 坐标失效，不是度量退化。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 由例 7.4，在任一合法的局部极坐标图中，
$$
(dr)^2+4r^2(d\theta)^2=4g^{\mathrm E}-3(dr)^2.
$$
右边在整个去心平面上都有定义：$g^{\mathrm E}$ 是欧氏度量，$r=\sqrt{x^2+y^2}$ 在那里是光滑函数。因此各局部表达式在重叠处一致。极坐标矩阵的对角元为 $1,4r^2$，非对角元为零。由于 $r>0$，由命题 7.2 得到一个光滑黎曼度量。

在直角坐标中，$dr(\partial_x)=x/r$，于是
$$
b(\partial_x,\partial_x)
=4-3\frac{x^2}{x^2+y^2}.
$$
沿 $x$ 轴趋于原点时，该值恒为 $1$；沿 $y$ 轴趋于原点时恒为 $4$。若存在连续延拓，则关于原点邻域内直角坐标基的相应矩阵元 $b(\partial_x,\partial_x)$ 应在原点连续。两个方向上的极限不同，产生矛盾。因此不存在连续双线性形式族的延拓，更不存在黎曼度量的延拓。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** 由定理 8.5，一维时只有一个联络系数，其值为
$$
\Gamma^1_{11}=\frac{(a^2)'}{2a^2}=\frac{a'}a.
$$
写 $Y=v\partial_x$。由式（8.1），
$$
\nabla_{\partial_x}Y
=\left(v'+\frac{a'}a v\right)\partial_x
=\frac{(av)'}a\,\partial_x.
$$
因为 $a>0$，所求方程等价于 $(av)'=0$。$U$ 的每个连通分支 $I$ 都是开区间，在其中任取两点，均可在两点间对 $av$ 使用中值定理。因此 $av$ 在 $I$ 上是常数 $c_I$。反过来，在每个分支独立选取一个实数 $c_I$，令 $v=c_I/a$，便得到一个解。各分支都是开集，所以这样定义的 $v$ 在 $U$ 上光滑。$I$ 上的长度平方为 $g(Y,Y)=a^2v^2=c_I^2$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** 欧氏度量矩阵为常数，由定理 8.5 和式（8.1），$D$ 就是其 Levi-Civita 联络。加上的项 $aX^1JY$ 对两个向量场分别是 $C^\infty(\mathbb R^2)$ 线性的，因而加上它不会改变定义 8.1 中的乘积法则，$\nabla^{(a)}$ 仍是联络。记欧氏内积为 $\langle\cdot,\cdot\rangle$。由 $J$ 的定义，
$$
\langle JY,Z\rangle=-Y^2Z^1+Y^1Z^2
=-\langle Y,JZ\rangle.
$$
因此将 $D$ 换成 $\nabla^{(a)}$ 时，相容等式右边多出的两项之和为 $aX^1(\langle JY,Z\rangle+\langle Y,JZ\rangle)=0$，故仍相容。

取 $X=\partial_1$、$Y=\partial_2$，有 $[X,Y]=0$，但
$$
\nabla^{(a)}_{\partial_1}\partial_2-
\nabla^{(a)}_{\partial_2}\partial_1=-a\partial_1.
$$
所以无挠必须有 $a=0$。此时联络就是无挠的 $D$，故条件也充分。

另取 $\overline\nabla_XY=D_XY+X^1Y^1\partial_1$。所加项同样对两个输入分别是光滑函数线性的，故这也是联络。它唯一的非零系数为 $\overline\Gamma^1_{11}=1$，由命题 8.4 知其无挠。不过将 $X,Y,Z$ 都取为 $\partial_1$，相容等式左边为 $0$，右边为 $2$，故不相容。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** 由定义 8.1，$A(fX,Y)=fA(X,Y)$。在
$$
A(X,fY)
=\bigl(X(f)Y+f\nabla_XY\bigr)
 -\bigl(X(f)Y+f\widetilde\nabla_XY\bigr)
$$
中，两项 $X(f)Y$ 抵消，故 $A(X,fY)=fA(X,Y)$。加法线性由两个联络的实双线性得到。按坐标基展开，
$$
A(X,Y)(p)=\sum_{i,j}X^i(p)Y^j(p)A(\partial_i,\partial_j)(p),
$$
该表达式表明联络之差在一点的取值仅依赖两个向量场在该点的值。

两条无挠等式相减，得 $A(X,Y)=A(Y,X)$。令 $B(X,Y,Z)=g(A(X,Y),Z)$，那么 $B$ 对前两项对称。两条相容等式相减，得 $B(X,Y,Z)=-B(X,Z,Y)$。把两种交换交替使用，可得
$$
\begin{aligned}
B(X,Y,Z)
&=B(Y,X,Z)=-B(Y,Z,X)=-B(Z,Y,X)\\
&=B(Z,X,Y)=B(X,Z,Y)=-B(X,Y,Z).
\end{aligned}
$$
因此对任意三个场，$B(X,Y,Z)=0$。特别地，取光滑场 $Z=A(X,Y)$，便有 $g(A(X,Y),A(X,Y))=0$。由每一点的正定性，$A(X,Y)=0$，故两个联络相同。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 例题 8.9 给出 $g(E,E)=1$、$g(E,H)=0$、$g(H,H)=r^{-2}r^2=1$。由 8.2 节的括号公式，
$$
[E,H]=\partial_r(r^{-1})\partial_\theta
=-r^{-2}\partial_\theta=-r^{-1}H.
$$
利用例题 8.9 的联络系数和定义 8.1，有
$$
\begin{aligned}
\nabla_EE&=0,\\
\nabla_EH&=-r^{-2}\partial_\theta+r^{-1}(r^{-1}\partial_\theta)=0,\\
\nabla_HE&=r^{-1}(r^{-1}\partial_\theta)=r^{-1}H,\\
\nabla_HH&=r^{-1}\bigl(\partial_\theta(r^{-1})\partial_\theta
                +r^{-1}(-r\partial_r)\bigr)=-r^{-1}E.
\end{aligned}
$$
特别地，$\nabla_EH-\nabla_HE=-r^{-1}H=[E,H]$，与无挠条件一致。

若 $E,H$ 是同一组光滑坐标下的坐标向量场，则它们作用于任意光滑函数时的混合偏导可交换，故 Lie 括号恒为零。然而 $[E,H](\theta)=-r^{-2}$ 处处非零，故二者不构成坐标向量场。式（8.3）的推导依赖于坐标场括号消失，不能仅根据标架的内积矩阵为常数而应用该公式。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 度量矩阵为 $\operatorname{diag}(1,b^2)$，逆矩阵为 $\operatorname{diag}(1,b^{-2})$。唯一可能非零的度量分量偏导是 $\partial_x g_{yy}=2bb'$。代入式（8.3）得到
$$
\Gamma^x_{yy}=-bb',\qquad
\Gamma^y_{xy}=\Gamma^y_{yx}=\frac{b'}b,
$$
其余系数均为零。写 $P=\partial_x$、$Q=\partial_y$。由定义 8.7，利用 $[P,Q]=0$ 和 $Q(b'/b)=0$，有
$$
\begin{aligned}
R(P,Q)P
&=\nabla_P\bigl((b'/b)Q\bigr)-\nabla_Q(0)
 =\left((b'/b)'+(b'/b)^2\right)Q
 =\frac{b''}{b}Q,\\
R(P,Q)Q
&=\nabla_P(-bb'P)-\nabla_Q\bigl((b'/b)Q\bigr)
 =-\bigl((b')^2+bb''\bigr)P+(b')^2P
 =-bb''P.
\end{aligned}
$$
若曲率处处为零，第一式和 $b>0$ 给出 $b''=0$。反过来，$b''=0$ 使两式都为零；由命题 8.8 的换序性质和坐标基检验，曲率处处为零。

由于 $I$ 是区间，中值定理先给出 $b'$ 为常数，再给出 $b(x)=cx+d$，其中 $c,d$ 是使 $cx+d$ 在 $I$ 上始终为正的常数。若 $I=\mathbb R$，$c\ne0$ 时这个仿射函数会在实轴的一端变成负数，故只有 $c=0$、$d>0$ 的情形。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** 在欧氏直角坐标中，(9.1) 给出的联络系数全为零，所以 (9.2) 中的协变加速度就是普通二阶导数。计算得
$$
\dot\gamma(t)=(-\sin t,\cos t),\qquad
\|\dot\gamma(t)\|=1,\qquad
\frac{D\dot\gamma}{dt}=\ddot\gamma(t)=-\gamma(t).
$$
对 $\eta=\gamma\circ f$，链式法则给出
$$
\eta''=f''(\dot\gamma\circ f)-(f')^2(\gamma\circ f).
$$
单位向量 $\gamma(f(s))$ 与 $\dot\gamma(f(s))$ 正交。若 $\eta$ 是测地线，由 (9.3) 有 $\eta''=0$；将上式与 $\gamma(f(s))$ 作内积便得 $-(f'(s))^2=0$。所以 $f'$ 在整个 $J$ 上为零，由中值定理，$f$ 恒定。反过来，恒定的 $f$ 给出常测地线。因此这样的映射恰为常映射。原来的圆周运动也说明，速率恒定并不足以成为测地线。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 由 (9.1)，
$$
\Gamma^x_{xx}=\frac12\mathrm e^{-2x}\frac{d}{dx}\mathrm e^{2x}=1.
$$
故 (9.3) 是 $\ddot x+(\dot x)^2=0$。令 $z(t)=\mathrm e^{x(t)}>0$，则
$$
\ddot z=\mathrm e^x\bigl(\ddot x+(\dot x)^2\bigr).
$$
因此原方程等价于 $\ddot z=0$。由 $z(0)=\mathrm e^a$、$\dot z(0)=\mathrm e^a b$，必有 $z(t)=\mathrm e^a(1+bt)$。反过来，只要 $1+bt>0$，取对数得到的
$$
x(t)=a+\log(1+bt)
$$
就满足原方程和初值。包含 $0$ 的最大定义区间为
$$
\begin{cases}
(-1/b,\infty),&b>0,\\
\mathbb R,&b=0,\\
(-\infty,-1/b),&b<0.
\end{cases}
$$
当 $b\ne0$，从区间内趋向有限端点 $-1/b$ 时，$1+bt$ 趋于 $0$，故 $x(t)\to-\infty$。曲线无法在 $\mathbb R$ 中连续延拓到该时刻，更不能作测地线延拓。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 将 (9.6) 的第二式乘以 $r^2$，得到
$$
0=r^2\ddot\theta+2r\dot r\dot\theta
=\frac{d}{dt}(r^2\dot\theta).
$$
所以 $h$ 在参数区间上恒定。由命题 9.4 和欧氏极坐标的度量 $dr^2+r^2d\theta^2$，
$$
c^2=\dot r^2+r^2\dot\theta^2=\dot r^2+\frac{h^2}{r^2}.
$$
若 $h\ne0$，则 $c>0$，从 $c^2\ge h^2/r^2$ 得 $r\ge |h|/c$。在某一时刻取等号，当且仅当该时刻 $\dot r=0$；这不意味着所选区间内一定有这样的时刻。

若 $h=0$，因为 $r>0$，必有 $\dot\theta=0$，再由 (9.6) 的第一式得 $\ddot r=0$。因此对区间内任意初时刻 $t_0$，
$$
\theta(t)=\theta(t_0),\qquad
r(t)=r(t_0)+\dot r(t_0)(t-t_0).
$$
反过来，这种形式满足 (9.6)，只要常角 $\theta(t_0)$ 属于所选极角区间，且整个参数区间上 $r(t)>0$。径向斜率为零时得到常曲线；斜率不为零时，不能用这支极坐标跨过 $r=0$。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 度量矩阵的对角元是 $1$ 和 $1+u^2$，逆矩阵的对角元是 $1$ 和 $(1+u^2)^{-1}$。只有 $g_{vv}$ 可能有非零偏导，且 $\partial_u g_{vv}=2u$。由 (9.1)，只有下列系数不恒为零：
$$
\Gamma^u_{vv}=-u,\qquad
\Gamma^v_{uv}=\Gamma^v_{vu}=\frac{u}{1+u^2}.
$$
由 (9.3)，方程为
$$
\ddot u-u\dot v^2=0,\qquad
\ddot v+\frac{2u}{1+u^2}\dot u\dot v=0.
$$
若 $u=u_0$ 恒定，这两式化为 $u_0\dot v^2=0$、$\ddot v=0$。因此 $v$ 是仿射函数，且在 $v$ 非恒定时必须有 $u_0=0$。反过来，在 $u=0$ 上取任意非恒定仿射函数 $v$，两式都成立。

对任意连接 $(0,v_0)$ 与 $(0,v_1)$ 的 $C^1$ 曲线 $(u(t),v(t))$，设参数区间为 $[a,b]$。由长度公式，
$$
L=\int_a^b\sqrt{\dot u^2+(1+u^2)\dot v^2}\,dt
\ \ge\int_a^b|\dot v|\,dt
\ \ge\left|\int_a^b\dot v\,dt\right|
=|v_1-v_0|.
$$
第一处不等式逐点成立，因为 $1+u^2\ge1$。取 $u(t)=0$、$v(t)=v_0+t(v_1-v_0)$，$0\le t\le1$，便达到这个下界。这也包括 $v_0=v_1$ 时的常曲线。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 记 $\rho(t)=\|\dot\gamma(t)\|_g$。曲线正则且度量光滑，所以速率平方为处处正的 $C^1$ 函数，取平方根得 $\rho>0$ 且 $\rho$ 为 $C^1$。由微积分基本定理，$s'(t)=\rho(t)>0$。于是 $s$ 是严格递增的 $C^2$ 函数；一维逆函数定理给出处处存在的 $C^2$ 局部逆。这些局部逆因单射性而拼成 $s(I)$ 上的逆 $t=t(s)$，且 $s(I)$ 是开区间。

设 $\eta(s)=\gamma(t(s))$。由 $dt/ds=1/\rho(t(s))$，$\eta$ 的速率为 $1$，并且
$$
\frac{d^2t}{ds^2}=-\frac{\rho'(t(s))}{\rho(t(s))^3}.
$$
式 (9.5) 的链式计算对任意 $C^2$ 曲线都成立。用 (9.2) 把它写成向量等式，得到
$$
\frac{D}{ds}\frac{d\eta}{ds}
=\left[
\frac{1}{\rho^2}\frac{D\dot\gamma}{dt}
-\frac{\rho'}{\rho^3}\dot\gamma
\right]_{t=t(s)}.
$$
若 $\eta$ 是测地线，左端为零，移项即得 $D\dot\gamma/dt=(\rho'/\rho)\dot\gamma$，其中 $\rho'/\rho$ 连续。

反过来，若 $D\dot\gamma/dt=\lambda\dot\gamma$，则由命题 9.4 证明中的恒等式 (9.4)，
$$
2\rho\rho'=2g(\lambda\dot\gamma,\dot\gamma)=2\lambda\rho^2.
$$
因为 $\rho>0$，所以 $\lambda=\rho'/\rho$。代回换参后的协变加速度，右端为零。由定义 9.2，$\eta$ 是测地线。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解。** 任一点的两个切向量都可写成同一基向量 $e$ 的倍数。由命题 10.2，$R(ae,be)Z=abR(e,e)Z=0$，末式来自首对反对称。曲率张量可以定义且为零，但一维切空间没有二维子空间，定义 10.3 的截面曲率没有可代入的截面。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解。** 这里 $f(x)=1+x^2>0$、$f''(x)=2$。由命题 10.4，$K=-2/(1+x^2)$，在每个有限 $x$ 上严格为负，故从不取零。命题 10.7 给出标量曲率 $-4/(1+x^2)$。当 $|x|\to\infty$ 时两者均趋于零，但在定义域内均无零点。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解。** $\tilde g$ 的矩阵是 $g$ 的 $c^2$ 倍，逆矩阵乘 $c^{-2}$；由于 $c$ 为常数，Christoffel 公式中前后两因子抵消，故联络相同。由 (10.1)，作为三线性向量值算子的 $R$ 相同。式 (10.3) 的分子乘 $c^2$、分母乘 $c^4$，得 $\tilde K=c^{-2}K$。定义 10.6 中的 Ricci 是同一线性映射的迹，故保持不变；用 $\tilde g$ 取其迹时，正交单位基可从 $e_i$ 换为 $c^{-1}e_i$，故 $\widetilde{\mathrm{Scal}}=c^{-2}\mathrm{Scal}$。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解。** 因末对反对称，$R(e_1,e_2)e_2$ 与 $e_2$ 正交，其 $e_1$ 分量按定义为 $K$，所以 $R(e_1,e_2)e_2=K e_1$；$R(e_1,e_2)e_1$ 与 $e_1$ 正交，与 $e_2$ 的内积为 $-K$，故它等于 $-K e_2$。任一单位向量 $v$ 按命题 10.7 都满足 $\operatorname{Ric}(v,v)=K$。用双线性扩展到全部向量，得到 $\operatorname{Ric}(v,v)=K g(v,v)$（零向量也成立）；由对称性将 $v+w$ 的等式减去 $v,w$ 各自的等式，再除以 $2$，即得 $\operatorname{Ric}(v,w)=K g(v,w)$。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解。** 在给定开区间内 $\cos(2x)>0$，且二次导数是 $-4\cos(2x)$，故 $K=4$。若把同一个系数矩阵代入端点，$g(\partial_y,\partial_y)$ 为零，矩阵不正定；(10.3) 的分母和命题 10.4 中被除的 $f$ 都为零。这不是对某个有效二维坐标中的黎曼度量求截面曲率，因而不能直接套公式。若另行指定光滑延拓及有效坐标，才有新的曲率计算问题。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解。** 欧氏直角坐标中曲率和联络系数均为零，Jacobi 方程化为 $Y''=0$，故 $Y(t)=A+tB$。取 $F(s,t)=p+sA+t(v+sB)$，每个 $s$ 对应的成员为仿射直线（允许初速度为零时的常曲线），且 $\partial_sF(0,t)=A+tB$。由于联络系数为零，初速度分量的一阶变化等于初速度沿出发点变化的协变导数。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解。** 由于 $D\dot\gamma/dt=0$，$DY/dt=b\dot\gamma$，再求导得零。曲率项也为零，因为 $Y$ 与 $\dot\gamma$ 成比例且曲率首对交替。对 $\gamma$ 的定义域中的闭有界子区间，取含它且闭包仍在定义域内的稍大开区间。对足够小的 $s$，映射 $t\mapsto t+s(a+bt)$ 把这个开区间送入原定义域，且斜率 $1+sb$ 非零。故 $F(s,t)=\gamma(t+s(a+bt))$ 是测地线变分，按第九章的仿射换参结论其各成员均为测地线；对 $s$ 求导给所需场。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解。** 令 $u=g(Y,T)$、$T=\dot\gamma$。和推导第九章式 (9.4) 时一样，把度量相容性的乘积法则沿曲线展开，但这次作用于 $g(Y,T)$。再用 $DT/dt=0$ 得 $u'=g(DY/dt,T)$，再求导得 $u''=g(D^2Y/dt^2,T)=-g(R(Y,T)T,T)=0$，末式来自第十章末对反对称性。故 $u$ 是仿射函数；它恒零当且仅当在一个时刻 $t_0$ 有 $g(Y(t_0),T(t_0))=g(DY/dt(t_0),T(t_0))=0$。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解。** 对 $t$ 求导得速度长度 $1$，再求导得 $\partial_{tt}F=-F/r^2$，是法向量；章中投影法的推导对半径 $r$ 的球面也成立，只要把投影写成 $W-(W\cdot p)p/r^2$。故各曲线为测地线，沿基准曲线的变分场为 $r\sin(t/r)(0,1,0)$。半径 $r$ 的球面通过 $p\mapsto rp$ 与单位球面对应，拉回的度量为 $r^2$ 倍，故按第十章练习 10.3 有 $K=1/r^2$。沿基准曲线 $T=\dot\gamma$ 与 $N=(0,1,0)$ 平行并为正交单位基，Jacobi 方程写成 $a''=0$、$b''+b/r^2=0$。从零初始位置出发的解为 $a(t)=\alpha t$、$b(t)=\beta\sin(t/r)$；若在另一正时刻同时为零，须有 $\alpha=0$，且非零解要求 $\beta\ne0$。最早的正时刻因此是 $\pi r$。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解。** 第十章命题 10.4 的计算给 $\nabla_{\partial_x}\partial_x=0$、$\nabla_{\partial_x}\partial_y=-\partial_y$。因此 $\gamma$ 的协变加速度为零，速率为 $1$，且 $DN/dt=e^t\partial_y-e^t\partial_y=0$。$N$ 的长度为 $e^t e^{-t}=1$，并与 $\dot\gamma$ 正交。此处 $K=-1$，所以分解 $Y=a\dot\gamma+bN$ 后，方程为 $a''=0$、$b''-b=0$。给定初值要求 $a(0)=a'(0)=b(0)=0$、$b'(0)=1$，得 $Y(t)=\sinh t\,N(t)$。一般从零初始位置出发的场为 $\alpha t\dot\gamma+\beta\sinh t\,N$；在任一正时刻，两标量因子 $t,\sinh t$ 都非零，两方向独立，故同时为零只可能是零场。于是无正共轭时刻。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 解。** 矩阵的第一顺序主子式为 $a^2>0$，行列式为 $a^2c^2-b^2>0$，故它确为正定矩阵。系数处处常数，Christoffel 符号为零，从 $p$ 以 $v$ 出发的测地线为 $p+tv$，故 $\exp_p(v)=p+v$。记 $\|v\|_g=\sqrt{a^2v_x^2+2bv_xv_y+c^2v_y^2}$。若 $v\ne0$，取 $e=v/\|v\|_g$。每条从 $p$ 到 $p+v$ 的分段 $C^1$ 曲线都满足
$$
L_g(\sigma)=\int\|\dot\sigma\|_g\,dt
\ge \int g(\dot\sigma,e)\,dt=g(v,e)=\|v\|_g.
$$
在导数不连续的分段拼接点，积分按各段相加，共同端点的增量相互抵消。直线段速率恒定，在参数区间 $[0,1]$ 上的长度为 $\|v\|_g$，达到下界。$v=0$ 时常曲线达到该下界。因此 $d_g(p,p+v)=\|v\|_g$。此最短性结论由所有同端点曲线的统一长度下界推出，而非仅由测地线方程推出。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 解。** 在每个角坐标段中，$\|\dot\sigma\|_g^2=\dot r^{\,2}+f(r)^2\dot\theta^{\,2}$。角坐标只相差加上 $2\pi$ 的整数倍，故角速度的平方在不同展开下相同。积分可得
$$
L_g(\sigma)\ge\int|\dot r|\,dt\ge r_1-r_0.
$$
取 $\theta$ 恒定、$r$ 从 $r_0$ 线性递增到 $r_1$，在给定流形内达到下界。取等要求分段光滑部分的角速度为零，因为 $f(r)>0$；若某处不为零，就在邻近的一段正长度区间使第一处不等式严格。因此角坐标沿整个曲线恒定，包括拼接点。同理第二处取等要求 $\dot r\ge0$，故 $r$ 单调不减。反过来，这两个条件下两处都取等。没有一步要把曲线延伸到 $r=0$。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 解。** 令 $F(s,t)=\exp_p(t(v+sw))$。它是测地线变分，令 $S=\partial_sF,T=\partial_tF$。限制 $s=0$ 的场 $S$ 由第十一章定理 11.3 满足 Jacobi 方程。$F(s,0)=p$ 给 $S(s,0)=0$；在 $t=0$，$T(s,0)=v+sw$ 都属于同一个切空间。用 $D_tS=D_sT$，在 $s=0$ 的协变初速度就是 $w$：留在 $p$ 的常基点使联络项为零。具有这组初值的 Jacobi 场唯一，故它就是给定的 $J$。可以在 $[0,1]$ 全段上用此变分构造它；任何同初值的另一个解由局部唯一性沿全段一致。取 $t=1$ 即得 $J(1)=(d\exp_p)_v w$。

在法坐标 $x=\exp_p^{-1}(q)$ 的正交基表示中，定理 12.4 给 $F=\frac12\sum_i(x^i)^2$，所以在中心也光滑，中心的各一阶偏导为零。对光滑函数，Hessian 的坐标分量为 $\partial_i\partial_jF-\Gamma^k_{ij}\partial_kF$，这是把 $\operatorname{Hess}F(X,Y)=X(YF)-(\nabla_XY)F$ 用在坐标方向所得。在中心连接项为零，余下 $\delta_{ij}$，恰等于 $g_p$ 的分量。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 解。** 设 $v\in T_pS_a^2=p^\perp$、$m=\|v\|>0$。曲线
$$
\gamma(t)=\cos(tm/a)p+\frac{a}{m}\sin(tm/a)v
$$
因 $p\perp v$ 且 $\|p\|=a$ 而留在球面上。它的初位、初速是 $p,v$，并有 $\ddot\gamma(t)=-(m/a)^2\gamma(t)$，即环境空间中的加速度是球面法向量。按第十一章的投影联络，切向加速度为零，所以它确是所求测地线。取 $t=1$ 得 $\exp_p(v)$ 的公式；$v=0$ 时取 $\exp_p(0)=p$。

对 $q$ 不等于 $p$ 或 $-p$，设 $\beta=\arccos(p\cdot q/a^2)\in(0,\pi)$。由公式，若 $\|v\|<\pi a$，必须有 $\|v\|/a=\beta$，且
$$
v=\frac{\beta}{\sin\beta}\bigl(q-\cos\beta\,p\bigr).
$$
反过来，右边与 $p$ 正交，且范数为 $a\beta$；代回指数公式得到 $q$。在开切球内只有 $v=0$ 送到 $p$，没有向量送到 $-p$，所以得到一一对应。这个逆在非中心点光滑，在中心由命题 12.2 的逆函数定理光滑，故是微分同胚。

取单位切向量 $u$。每个 $0<t<\pi a$ 都可取半径 $t<R<\pi a$ 应用定理 12.4，得到 $d_g(p,\exp_p(tu))=t$。而 $\exp_p(tu)\to -p$ 当 $t\uparrow\pi a$；由命题 12.1 和距离函数连续性，$d_g(p,-p)=\pi a$。每个这样的方向都给一条达到此长度的大圆半弧。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 解。** 在展开的坐标 $(a\theta,z)$ 中，可以到达的终点是 $(a(\pi+2\pi k),h)$。只有 $k=0$ 和 $k=-1$ 令水平位移的绝对值最小，等于 $\pi a$。其他整数给严格更长的欧氏段。记 $\ell=\sqrt{\pi^2a^2+h^2}$，这两个最小位移分别为 $(\pi a,h)$ 与 $(-\pi a,h)$，投回圆柱得到两条不同的最短测地线。由于在展开图中每条测地线都是直线，单位速率、以 $p$ 为时刻 $0$ 时，它们的初速度是 $(\pi a,h)/\ell$ 与 $(-\pi a,h)/\ell$，终点时刻都是 $\ell$。作为指数映射在时刻 $1$ 的输入，则分别乘以 $\ell$。

在任意点附近取展开角坐标，指数映射的坐标表达为平移后的线性映射 $(u,w)\mapsto(u/a,w)$，其微分满秩。此处最短测地线的不唯一性来自指数映射的全局非单射性，而非局部微分的退化。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 解。** 令 $s(x)=\int_1^x t^{-\alpha}\,dt$。因为 $ds/dx=x^{-\alpha}>0$，$s$ 是到其像的光滑一一坐标，且 $g_\alpha=ds^2$。每条分段曲线的长度都是 $s$ 坐标的总变差，故不小于两端差的绝对值。反过来，$s$ 的像是区间，其中两点之间的线段可以拉回，达到这个下界。所以距离为 $|s(x_2)-s(x_1)|$。

若 $\alpha=1$，$s=\log x$，两端分别趋于 $-\infty$ 与 $+\infty$，整个 $\mathbb R$ 都在像里，距离完备。若 $\alpha\ne1$，则 $s=(x^{1-\alpha}-1)/(1-\alpha)$。当 $\alpha<1$ 时，$x\downarrow0$ 对应有限左端点 $-1/(1-\alpha)$，而 $x\uparrow\infty$ 对应 $+\infty$。当 $\alpha>1$ 时，$x\downarrow0$ 对应 $-\infty$，而 $x\uparrow\infty$ 对应有限右端点 $1/(\alpha-1)$。有有限端点时可取趋向它的 $s$-坐标 Cauchy 序列，原流形中无极限。因此仅 $\alpha=1$ 距离完备，也仅在这一情形测地完备。还可直接在 $s$ 坐标中看见：单位速率直线到有限端点只需有限时间。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 解。** 设两端为 $(p,q)$、$(p',q')$，分量距离记为 $D_M=d_g(p,p')$、$D_N=d_h(q,q')$。任一乘积曲线的速度范数不小于任一投影曲线的速度范数，故距离至少为 $\max(D_M,D_N)$。反过来，先保持 $N$ 的坐标为 $q$、在 $M$ 上走到 $p'$，然后保持 $p'$ 不变、在 $N$ 上走到 $q'$。选两段分别逼近其下确界，得乘积距离不大于 $D_M+D_N$。

由下界，乘积中的 Cauchy 序列的两个投影分别 Cauchy；若两因子完备，就各有极限，由上界知两极限组成乘积的极限。若乘积完备，取任一分量的 Cauchy 序列，与另一非空因子中的固定点组成乘积序列。上界知它在乘积中 Cauchy，下界知其乘积极限投影为原序列的极限。所以乘积完备当且仅当两因子都完备。

为求更精确的下界，对任一曲线的两个分速度取长度 $u(t),w(t)\ge0$。对向量函数 $(u,w)$ 积分，欧氏三角不等式给
$$
\int\sqrt{u^2+w^2}\,dt\ge
\sqrt{\left(\int u\,dt\right)^2+\left(\int w\,dt\right)^2}\ge\sqrt{D_M^2+D_N^2}.
$$
第一步也可把左端的被积函数与 $(u,w)$ 在其积分向量方向上的投影比较；该向量为零时不等式直接成立。若两因子完备，由定理 13.2 选择两条最短测地线，分别在 $[0,1]$ 上取常速 $D_M,D_N$，距离为零则取常曲线。它们的乘积有恒定速率 $\sqrt{D_M^2+D_N^2}$，达到下界。这就给出了所求公式。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 解。** 对每条适用的曲线有 $L_h\ge\sqrt c\,L_g$，取下确界得 $d_h\ge\sqrt c\,d_g$。因此 $d_h$-Cauchy 序列也是 $d_g$-Cauchy 序列。若 $g$ 完备，则该序列在 $d_g$ 下收敛；由于两种距离诱导相同的流形拓扑，该序列在 $d_h$ 下也收敛于同一点。论证仅需单向长度估计，无需全局统一的反向估计。

反例取 $\mathbb R$ 上的 $g=dx^2$、$h=(1+x^2)^{-2}dx^2$，则 $h\le g$。$s=\arctan x$ 使 $h=ds^2$，其像是 $(-\pi/2,\pi/2)$，并且距离是 $s$-坐标差的绝对值（任意路径的总变差不小于端点差，线段取等）。取 $x_n=n$，其 $s$ 坐标趋于 $\pi/2$，故是 $d_h$-Cauchy 序列却没有极限。因此 $g$ 完备而 $h$ 不完备。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 解。** 流形 $N$ 内的曲线作为 $M$ 中的曲线时长度不变。由于 $M$ 中允许的路径包含所有子流形内路径，有 $d_M|_{N\times N}\le d_N$。故 $d_N$-Cauchy 序列在 $M$ 中为 Cauchy 序列，由完备性收敛于 $z\in M$。因 $N$ 闭，有 $z\in N$。嵌入条件保证 $N$ 的流形拓扑等于 $M$ 诱导的子空间拓扑；由命题 12.1，序列在 $N$ 的流形拓扑中趋于 $z$ 等价于在 $d_N$ 下趋于 $z$。故 $N$ 距离完备。这里不要求 $d_N=d_M|_{N\times N}$，该等式一般未必成立。

取 $M=\mathbb R^2$ 的欧氏度量，令 $N=\{(x,0):x>0\}$。它是无边界的嵌入子流形，却不闭；诱导距离等于两个 $x$ 坐标之差的绝对值。序列 $(1/n,0)$ 在 $N$ 内 Cauchy、在 $M$ 中收敛到不属于 $N$ 的原点，故没有 $N$ 内的极限。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 解。** 任一可用曲线的欧氏长度至少是两端的欧氏距离。若两点间的线段不经过 $0$，线段即可取等。若线段经过 $0$，两端位于过原点的同一直线的反向射线上。取 $\varepsilon>0$ 小于两端到原点的距离，替换直径长 $2\varepsilon$ 的线段为半径 $\varepsilon$ 的半圆弧，其余线段保留。结果是一条躲开原点的分段光滑曲线，长度为欧氏距离加 $(\pi-2)\varepsilon$。取 $\varepsilon\downarrow0$ 得两个距离相等。

假设存在从 $(-1,0)$ 到 $(1,0)$、长度为距离 $2$ 的曲线，则积分不等式 $\|\dot\sigma\|\ge\dot x$ 必取等。由各段速度的连续性，各段均满足 $\dot y=0$、$\dot x\ge0$。于是曲线始终在 $y=0$ 上，且连续的 $x$ 坐标从 $-1$ 变到 $1$，由介值定理必经过 $0$，矛盾。因此距离可由曲线长度任意逼近，但不存在达到距离的曲线。

测地线 $\gamma(t)=(-1+t,0)$ 在 $t<1$ 时有定义且速率为 $1$，它在有限时刻 $1$ 趋于原点，不能继续为该流形内的连续曲线。另取 $(1/n,0)$，由距离的公式知它是 Cauchy 序列，欧氏极限是删去的原点，故在 $M$ 中也无极限。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 题解。** 写 $T=\dot\gamma$。有 $D_t T=0$、$|T|=1$，故 $D_t(fT)=f'T$。又 $R(T,T)=0$，所以 $I(V,V)=\int_0^L(f')^2dt$。由 $\langle W,T\rangle=0$ 求导知 $\langle D_tW,T\rangle=0$，于是式 (14.1) 中混合项两部分都为零：$I(V,W)=0$。对一个两端为零且指标为负的场，拆作 $V+W$ 后切向部分的指标非负，故法向部分的指标仍严格为负。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 题解。** $N$ 平行且单位，$R(N,\dot\gamma)\dot\gamma=KN$。因此
$$
I(V,V)=\frac{\pi^2}{L^2}\int_0^L\cos^2(\pi t/L)dt-K\int_0^L\sin^2(\pi t/L)dt
=\frac{\pi^2-KL^2}{2L}.
$$
两个三角函数的平方在这个区间都积分为 $L/2$。$L<\pi/\sqrt K$ 时结果为正，等于该阈值时为零，超过阈值时为负并实际给出缩短方向。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 题解。** 在平行标架里分解初始导数为 $D_tJ(0)=cT(0)+w$，$w\perp T(0)$，将 $w$ 平行移动为 $W(t)$。曲率算子在切线上为零，在法空间上为 $K$ 倍恒等：其二次型对每个法向量等于 $K$ 倍范数平方，由对称性极化即得。于是
$$
J(t)=ctT(t)+s_K(t) W(t),\qquad
s_K(t)=
\begin{cases}
\sin(\sqrt K\,t)/\sqrt K,&K>0,\\
t,&K=0,\\
\sinh(\sqrt{-K}\,t)/\sqrt{-K},&K<0.
\end{cases}
$$
各式直接满足零初值和所给初导数。若 $t>0$ 时场为零，切向和法向分别为零，所以 $c=0$；非零解要求 $w\ne0$ 且 $s_K(t)=0$。当 $K>0$，这些时刻是区间内的 $j\pi/\sqrt K$，其中 $j=1,2,\ldots$，每个的初始导数空间为 $T(0)^\perp$，重数 $n-1$；当 $K\le0$ 无正根。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 题解。** 展开到 $\mathbb R^2$ 后，指标型是 $\int_0^L |V'|^2\,dt$，Jacobi 方程为 $J''=0$，只能由零场在两个不同时刻同时取零。另一方面，连接给定端点的任意曲线从 $(0,0)$ 提升后，到达 $(L+2\pi k,0)$ 中的一个，且长度等于提升长度，不小于 $|L+2\pi k|$。直线段又能达到每个这样的长度。因此实际距离是 $2\pi-L$（取 $k=-1$），而原曲线走了 $L$。较短路径与原路径的提升终点不同，不能通过固定端点的连续变形互相变换，故不属于定理 14.2 所检验的二阶扰动。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 题解。** 在定理 14.2 的平行标架中，所有始于零的 Jacobi 场写作 $Y(t)c$。$Y(L)$ 可逆，故给定 $w$ 后取唯一 $c=Y(L)^{-1}w$。任意同端点场 $V$ 可写成 $J+U$，其中 $U$ 在两端为零。分部积分并用 Jacobi 方程得 $I(J,U)=0$ 和 $I(J,J)=\langle D_tJ(L),w\rangle$。所以
$$
I(V,V)=\langle D_tJ(L),w\rangle+I(U,U).
$$
由定理 14.2，当 $U\ne0$ 时末项严格为正。因此最小值为 $\langle D_tJ(L),w\rangle$，且恰在 $V=J$ 时取到。对非零末端值 $w$，该最小值未必为正；定理的正性结论针对零端点差场 $U$。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 题解。** 初速 $v$ 给提升为 $t\mapsto tv$ 的直线，故 $\exp_{[0]}(v)=[v]$。这是一个覆盖，不是全局微分同胚，因为任意格子向量的像都是 $[0]$。每条到 $[(a,b)]$ 的曲线提升后终点为 $((2k+1)a,(2\ell+1)b)$，其中 $k,\ell\in\mathbb Z$。由欧氏长度下界，其长度至少 $\sqrt{a^2+b^2}$，等号需要终点坐标分别为 $\pm a,\pm b$，且提升是直线段（规定恒速）。四种符号组合均给一条这样的测地线，且初速度不同。因此距离是 $\sqrt{a^2+b^2}$，恰有四条最短测地线；它们的存在不违反单连通情况下的唯一性。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 题解。** 用定理 15.2 把 $r>0$ 与切平面单位方向 $\theta\in\mathbb R/(2\pi\mathbb Z)$ 送到 $M\setminus\{p\}$。径向速度单位，角方向由 Jacobi 场 $J$ 给出。初始方向按单位角速率变化，故 $J(0)=0$，初导数是与径向垂直的单位向量。由练习 14.3，$J(r)=\kappa^{-1}\sinh(\kappa r)N(r)$，其中 $N$ 为平行单位法向；Gauss 引理也给两方向正交。故
$$
g=dr^2+\left(\frac{\sinh(\kappa r)}{\kappa}\right)^2d\theta^2.
$$
圆周上 $r$ 固定、角变化 $2\pi$，故其长度为 $2\pi\sinh(\kappa r)/\kappa$。当 $r\downarrow0$，它与欧氏公式 $2\pi r$ 的比趋于一。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 题解。** 令 $\sigma$ 为从 $q$ 到 $z$ 的恒速测地线。$C$ 的测地凸性保证 $\sigma(t)\in C$，因此 $d_M(p,q)^2\le d_M(p,\sigma(t))^2$。结合式 (15.6)，对 $0<t\le1$ 得
$$
d_M(p,q)^2\le(1-t)d_M(p,q)^2+t\,d_M(p,z)^2-t(1-t)d_M(q,z)^2.
$$
移项并除以 $t$，得到 $d_M(p,z)^2-d_M(p,q)^2\ge(1-t)d_M(q,z)^2$。令 $t\downarrow0$ 即得。闭性用于最近点存在性证明中的极限归属，而测地凸性保证比较式所用的中间点仍在 $C$ 中，而只知道 $C$ 闭不能推出这一点。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 题解。** 由式 (15.4) 及内积公式，
$$
d_M(x,y)\ge |a u-b v|
=\sqrt{a^2+b^2-2ab\cos\theta}.
$$
$a=b$ 时，这是 $2a\sin(\theta/2)$。在 $\theta=0$ 时两点在同一径向线上，径向路段给上界 $|a-b|$，即等于下界。在 $\theta=\pi$ 时经 $p$ 的径向线从一侧走到另一侧，长度 $a+b$，也等于下界。对中间角度这里只断言下界。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 题解。** 设 $r=d_M(p,x)>0$，写 $W=\dot\sigma(0)$。由练习 15.2 的 Jacobi 场形式，任何终点为这样的法向量 $W$ 的径向变分场，长度函数在径向时刻 $r$ 的对数导数是 $\kappa\coth(\kappa r)$。因为 $|W|=1$，正文中 Hessian 与 Jacobi 导数的关系给 $\operatorname{Hess}r(W,W)=\kappa\coth(\kappa r)$。又 $dr(W)=0$ 且 $\sigma$ 是测地线，所求二阶导是 $\kappa r\coth(\kappa r)$。对 $z=\kappa r>0$，令 $h(z)=z\cosh z-\sinh z$，则 $h(0)=0$、$h'(z)=z\sinh z>0$。所以 $z\coth z>1$，与欧氏相比确为严格不等式。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** 欧氏曲率为零，平行标架常值，故 $A_u''=0$、$A_u=tI$。因此 $S_u=I/t$、$J_p=t^{n-1}$、$m_u=(n-1)/t$。代入矩阵方程有 $-I/t^2+I/t^2=0$；对数行列式微分为 $(n-1)/t$；迹方程中 $m_u'=-(n-1)/t^2$、$\operatorname{tr}S_u^2=(n-1)/t^2$、Ricci 为零，三项相加为零。外法向在半径 $t$ 的球上是 $n(x)=(x-p)/t$，沿切向的导数为正的 $1/t$ 倍切向量，所以与本章形算子约定相符。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 二维时角密度仅一列，为 $s_\kappa(t)$。积分 $2\pi\int_0^\rho s_\kappa(t)\,dt$，依次为
$$
2\pi(1-\cos\rho),\qquad \pi\rho^2,\qquad 2\pi(\cosh\rho-1).
$$
首项都是 $\pi\rho^2$，相对的二阶修正依次为 $-\rho^2/12,0,+\rho^2/12$。由于二维 $\operatorname{Scal}=2\kappa$，(16.4) 给相对修正 $-\operatorname{Scal}\rho^2/(6\cdot4)=-\kappa\rho^2/12$，完全一致。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 由 (16.5)，将任意单位方向的二阶系数乘以 $-6$ 即得 $\operatorname{Ric}(u,u)$。以二次齐次性将该值扩展为全部切向量上的二次型 $Q(v)$，再按极化恒等式
$$
\operatorname{Ric}(v,w)=\frac{Q(v+w)-Q(v-w)}4
$$
恢复双线性形式。球体积的修正只给它的迹。维数至少三时，迹不能决定 Ricci。例如，在任意维半径 $a$ 的圆球面上，第十一章投影联络的推导仍成立：记环境空间普通微分为 $D$，位置向量为 $p$，由 $Y\cdot p=0$ 求导知 $D_XY=\nabla_XY-a^{-2}g(X,Y)p$。将 $D_XD_YZ-D_YD_XZ-D_{[X,Y]}Z=0$ 投影至切空间，因 $D_Xp=X$，得到 $R(X,Y)Z=a^{-2}(g(Y,Z)X-g(X,Z)Y)$，故 $n$ 维圆球面的 Ricci 为 $(n-1)a^{-2}g$。在乘积坐标中，度量矩阵各对角块只依赖本因子坐标，Christoffel 公式给纯因子联络保持不变、混合联络系数为零；曲率公式随即给纯因子曲率保持不变，混合曲率项为零。因此 $S^2(1)\times\mathbb R$ 与 $S^3(\sqrt3)$ 都有标量曲率 $2$，但其 Ricci 特征值分别是 $(1,1,0)$ 和 $(2/3,2/3,2/3)$；更高维可再乘欧氏因子。两者第一个球体积修正相同，而方向数据不同。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** 乘积内两点间距离平方是两因子距离平方之和：对任意路径，用分量速率向量在 $\mathbb R^2$ 的三角不等式积分给下界；在两个因子取常速最短段并同步走达到它。故以 $(p,0)$ 为心，在高度 $z$ 处（$|z|<\rho$），截面是半径 $\sqrt{\rho^2-z^2}$ 的球面圆盘。由前题的球面公式，体积为
$$
2\pi\int_{-\rho}^{\rho}\bigl(1-\cos\sqrt{\rho^2-z^2}\bigr)\,dz.
$$
代入 $1-\cos s=s^2/2-s^4/24+O(s^6)$，两项积分分别用 $\int(\rho^2-z^2)\,dz=4\rho^3/3$ 与 $\int(\rho^2-z^2)^2\,dz=16\rho^5/15$，均取 $[-\rho,\rho]$。得到 $4\pi\rho^3/3-4\pi\rho^5/45+O(\rho^7)$。相对修正为 $-\rho^2/15$，正对应三维 $\operatorname{Scal}=2$ 时的 $-2\rho^2/(6\cdot5)$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 记 $\mathcal R_0=\mathcal R_u(0)$。Taylor 式给 $A_u'=I-t^2\mathcal R_0/2+O(t^3)$，而
$$
A_u^{-1}=t^{-1}(I+t^2\mathcal R_0/6+O(t^3)).
$$
相乘得 $S_u=t^{-1}I-\tfrac t3\mathcal R_0+O(t^2)$，因此
$m_u=(n-1)/t-\tfrac t3\operatorname{Ric}_p(u,u)+O(t^2)$。当 $\kappa>0$ 恒定时，精确值为 $S_u=\sqrt\kappa\cot(\sqrt\kappa t)I$。其展开是 $t^{-1}-\kappa t/3+O(t^3)$ 乘单位阵，确认二项的符号。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** 取 $\kappa=0$，有 $V_0(r)=\omega_n r^n$。比较 $\lambda r$ 与 $r$ 的体积比，分别乘各自分母即可得所求不等式。它只给增长上界。对紧平坦环面，曲率仍为零，但半径超过直径后球就是全环面，体积不再随 $r$ 变大。事实上在很小的半径下体积精确为 $\omega_n r^n$，变化从切割方向和全局识别开始，并非局部曲率突然改变。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 二维的 Ricci 等于 $K g$，所以可取 $\kappa=-1$。模型面积为 $2\pi\int_0^\rho\sinh t\,dt=2\pi(\cosh\rho-1)$，它上界实际面积。其远距离指数率为 $\lim_{\rho\to\infty}\rho^{-1}\log(2\pi(\cosh\rho-1))=1$。比较式只有一侧；例如欧氏平面满足曲率下界却只有 $\pi\rho^2$ 的面积增长，指数率为零。所以上界的增长方式不一定由实际曲面达到。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 提升到欧氏平面后，射线沿圆周方向的位移为 $ta$，商距离由格子平移 $ta+kL$ 中的最小绝对值和不变的竖直位移确定。该射线保持最短当且仅当 $|ta|\le L/2$，故 $a\ne0$ 时切割时刻为 $c_p=L/(2|a|)$，$a=0$ 时为无穷。对大于 $L/2$ 的半径 $r$，取代表区间 $[-L/2,L/2]$ 为横坐标，球面积为 $\int_{-L/2}^{L/2}2\sqrt{r^2-x^2}\,dx$。除以 $r$ 后被积函数一致趋于 $2$，故极限为 $2L$。因此局部平坦并不蕴含大半径球面积的二次增长。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 令 $L=\pi/\sqrt\kappa$，用证明中的 $V_j(t)=\sin(\pi t/L)E_j(t)$。最短性给每个指标值非负，而迹估计在此长度给总和不大于零，故每个 $I(V_j,V_j)=0$。指标型半正定，考察 $I(V_j+sW,V_j+sW)\ge0$ 对两种小符号 $s$ 得线性项必为零，所以 $I(V_j,W)=0$ 对任意固定两端的光滑场 $W$ 成立。分部积分后得 $\int_0^L\langle D_t^2V_j+R(V_j,\dot\gamma)\dot\gamma,W\rangle dt=0$。取 $W$ 为括号中的光滑场乘任意支撑于内部的非负光滑截断函数，即得这一场在内部恒为零。因而 $D_t^2V_j+R(V_j,\dot\gamma)\dot\gamma=0$。因为 $\sin(\pi t/L)$ 在内部正且 $E_j$ 平行，除掉该因子得 $R(E_j,\dot\gamma)\dot\gamma=\kappa E_j$。这些 $E_j$ 张成所有径向法向，故任意径向截面曲率都等于 $\kappa$。此处只得到沿此段的结论。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 在两因子的乘积坐标图中，度量矩阵为各因子度量矩阵构成的分块对角阵，各块只依赖相应因子的坐标。由 Christoffel 公式，纯同因子联络系数与该因子的一致，而混合联络系数为零。代入坐标基上的曲率公式，混合曲率项也为零，纯同因子项等于该因子上的曲率。因此 Ricci 的特征值分别是第一因子上的 $1/R_1^2$ 与第二因子上的 $1/R_2^2$，各重复两次。四维的条件是 $\operatorname{Ric}\ge3\kappa g$，所以所求最大值为 $1/(3\max(R_1,R_2)^2)$。乘积距离平方是两因子距离平方之和（先对分量速率积分用三角不等式，再取各因子最短段以常速同走），两边同时取对跖点便达到实际直径 $\pi\sqrt{R_1^2+R_2^2}$。它至多为 $\pi\sqrt2\max(R_1,R_2)$，仍严格小于 Bonnet–Myers 的 $\pi\sqrt3\max(R_1,R_2)$，所以此乘积不取等。

</div>

## 第十八章

[返回本章习题](18_surface_connection_forms_and_holonomy.md#习题)

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解。** 径向、角向标架是将平直笛卡尔标架按极角 $\vartheta$ 旋转所得。笛卡尔标架的联络一形式为零，故极坐标标架的 $\omega=d\vartheta$（在各局部实角提升下求微分）。沿逆时针圆的积分为 $2\pi$。由 (18.5)，该标架给出的回转角代表为 $-2\pi$，其对应旋转为恒等映射。平行向量在全局笛卡尔标架中的分量恒定；沿闭路旋转一周的是极坐标标架。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解。** $\vartheta=\pi/3$ 时 $\omega(\partial_\lambda)=1/2$，故正向一周的回转角为 $-\pi=\pi\bmod2\pi$。北侧球冠面积为 $2\pi(1-\cos(\pi/3))=\pi$，与该角类相符。$\vartheta=\pi/2$ 时 $\omega(\partial_\lambda)=0$，故回转角为零，北半球面积为 $2\pi$，仍给同一角类。比较对象为旋转角的模整周类，而非两个任意实数代表；故尽管半球曲率积分非零，沿赤道平行移动的回转仍为恒等旋转。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解。** 写 $s=1+x^2+y^2$，则 $u_x=-2x/s,u_y=-2y/s$，相加得到
$$
\Delta u=-\frac4s+\frac{4(x^2+y^2)}{s^2}=-\frac4{s^2}.
$$
又 $e^{2u}=4/s^2$，所以由 (18.7)，$K=-\frac{s^2}{4}(-4/s^2)=1$。这是直接从度量系数求出的结果；不必先辨认成哪个球面的坐标图。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解。** 旧标架 $\omega=0$，旋转 $m\vartheta$ 后 (18.2) 给 $\omega'-\omega=m\,d\vartheta$。在该圆环里 $d\vartheta=(-y\,dx+x\,dy)/(x^2+y^2)$ 是全域光滑一形式，沿正向绕孔一周的积分为 $2\pi$。故新旧联络形式之差的周期为 $2\pi m$。任何全域实值光滑函数的微分沿闭路积分为零，因此 $m\ne0$ 时不可能为这样的微分；$m=0$ 时可取常值函数。无论 $m$ 是哪个整数，所得平行回转模 $2\pi$ 均不变。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解。** 充分小的盘包含在一张坐标图中，存在由坐标 Gram–Schmidt 得到的正向标架。定理 18.2 给回转类为 $\int_{D_r(p)}K\,dA\bmod2\pi$。小球面积趋于零，且 $K$ 在附近有界，所以这个积分趋于零、绝对值最终小于 $\pi$；它已是所要趋向零的角代表，没有再加非零整数周的余地。由 $K$ 连续，
$$
\left|\int_{D_r(p)}K\,dA-K(p)\operatorname{area}(D_r(p))\right|
\le\sup_{D_r(p)}|K-K(p)|\operatorname{area}(D_r(p)).
$$
法坐标的面积密度在中心为一，故 $\operatorname{area}(D_r(p))/(\pi r^2)\to1$。两端除 $\pi r^2$ 得所求极限。

</div>

## 第十九章

[返回本章习题](19_gauss_bonnet_with_boundary_and_corners.md#习题)

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解。** 外圆周取逆时针方向，单位切向的协变加速度指向圆心，且与 $JT$ 同向，故 $k_g=1/R_{\mathrm{out}}$，积分为 $2\pi$。内圆周的诱导方向为顺时针；$JT$ 指向圆环内部（背离孔中心），协变加速度仍指向孔中心，故 $k_g=-1/R_{\mathrm{in}}$，积分为 $-2\pi$。区域 Gauss 曲率及角项均为零，总和为零，与圆环的 $\chi=0$ 一致。若将内圆周也取逆时针方向，其左侧指向孔内而非圆环，故不符合公式要求的诱导边界定向。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解。** 纬线正向切向为 $e_2$，在例 18.3 的标架中切角恒为 $\pi/2$，故 (19.1) 给 $k_g ds=\cos\vartheta_0\,d\lambda$。因为 $ds=\sin\vartheta_0\,d\lambda$，有 $k_g=\cot\vartheta_0$，周界积分为 $2\pi\cos\vartheta_0$。北侧球冠面积为 $2\pi\int_0^{\vartheta_0}\sin\vartheta\,d\vartheta=2\pi(1-\cos\vartheta_0)$；该闭球冠不包含南极，从南极作立体投影得到包含该球冠邻域的光滑坐标图，纬线映为圆，球冠映为圆盘，因而可应用定理 19.1。乘 $K=1$ 后和边界积分相加恰为 $2\pi$。当 $\vartheta_0>\pi/2$，$\cos\vartheta_0<0$，有号曲率为负，因为边缘的切向弯曲指向较小的南侧球冠，而正向边界的左侧仍是所选北侧大球冠。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解。** 八分体的三顶点在三条互相垂直的坐标轴上。两条相邻大圆弧在共同轴端的切向分属另外两个正交轴向，故三内角都为 $\pi/2$。总面积占全球八分之一，即 $4\pi R^2/8=\pi R^2/2$。每边为测地弧，$k_g=0$；由 Gauss–Bonnet，曲率积分是角盈 $3\pi/2-\pi=\pi/2$，也可用 $R^{-2}$ 乘面积核对。该闭曲面片包含于以八分体中心方向为球心方向的开半球，因为面片任一点与该方向的内积均为正；因此其邻域有光滑正向正交单位标架，满足定理 18.2。该定理给正向边界回转 $\pi/2\bmod2\pi$；逆行则取负。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解。** 三内角之和为 $\pi/4+\pi/4+\pi/6=2\pi/3$，角亏为 $\pi/3$，故面积 $A=\pi/(3\kappa^2)$。将度量整体乘 $\lambda^2$ 不改变内角及 Levi–Civita 联络，因为 Christoffel 公式中的常数因子相消。截面曲率定义中的分子乘 $\lambda^2$、Gram 行列式乘 $\lambda^4$，故曲率乘 $\lambda^{-2}$；面积乘 $\lambda^2$，因此 $K\,dA$ 不变，总曲率积分和角亏均保持不变。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解。** 正向欧氏单位切向若为 $(\dot x,\dot y)$，其中导数按 $ds_{\mathrm{eucl}}$ 取，则 $n_{\mathrm{out}}=(\dot y,-\dot x)$。共形因子只缩放长度，不改切向相对于共形标架的方向角，所以 $d\phi=k_{\mathrm{eucl}}ds_{\mathrm{eucl}}$。同时由 (18.7)，$\omega|_{\partial D}=(-u_y\dot x+u_x\dot y)ds_{\mathrm{eucl}}=\partial_{n_{\mathrm{out}}}u\,ds_{\mathrm{eucl}}$。代入 (19.1) 即得题中关系；若比较曲率本身，还要除以 $ds_g/ds_{\mathrm{eucl}}=e^u$。内部曲率积分为 $-\int_D\Delta u\,dx\,dy$，与边界的法导数积分按 Green 公式消去，最后只剩欧氏切角一周的积分 $2\pi$，与盘的 Euler 示性数一相符。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解。** 正交与单位长度给 $\gamma(t)$ 始终在球面且速度恒为一；$t=0$ 时的初值正是 $(x,v)$。欧氏加速度为 $\ddot\gamma=-\gamma$，平行于球面的法向，所以它的切向投影为零，诱导 Levi–Civita 联络下的协变加速度也为零。这就是测地线。单位切丛流为
$$
\varphi_t(x,v)=(x\cos t+v\sin t,\ -x\sin t+v\cos t).
$$
若该有向单位切向量回到自身，由 $x,v$ 的线性无关性，必有 $\cos t=1$ 且 $\sin t=0$。故最小正周期为 $2\pi$ 而非 $\pi$；半周期时基点和速度均为原向量的相反向量。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解。** 在单位余切壳上 $p=(\cos\theta,\sin\theta)$，故
$$
\alpha=\cos\theta\,dx+\sin\theta\,dy,\quad
d\alpha=d\theta\wedge(-\sin\theta\,dx+\cos\theta\,dy),\quad
\alpha\wedge d\alpha=-dx\wedge dy\wedge d\theta .
$$
对 $R=a\partial_x+b\partial_y+c\partial_\theta$，零收缩条件给 $c=0$ 且 $-a\sin\theta+b\cos\theta=0$；再用 $\alpha(R)=1$ 得 $(a,b)=(\cos\theta,\sin\theta)$，与平坦测地线保持方向不变相符。绝对值后的体积密度是基点面积 $|dx\,dy|$ 乘单位方向圆的弧长 $|d\theta|$，与 (20.2) 一致。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解。** 因 $g_c^{-1}=c^{-2}g^{-1}$，余切向量 $cp$ 在 $g_c$ 下的范数与 $p$ 在 $g$ 下相同，故映射 $J_c(x,p)=(x,cp)$ 送原壳到新壳。它不改变基点，所以 $J_c^*\alpha_c=c\alpha$，也有 $J_c^*d\alpha_c=c\,d\alpha$。可检验 $J_{c*}(R/c)$ 与新接触形式的配对为一、与其外微分的收缩为零，故恰是新 Reeb 场。换言之，新流经过时间 $t$ 对应原流经过 $t/c$。从 (20.1) 看密度被拉回为 $c^n d\mu$；从乘积看，基点体积乘以 $c^n$，单位球对应 $v\mapsto v/c$ 是把 $g$ 下的内积等距送到 $g_c$ 下的内积，方向球面积不变。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解。** 在壳上 $|p|_g^2=2(E-V(x))>0$，所以纤维径向场 $Z$ 的 $dH(Z)$ 为正，仍横截能量壳。套用 $\iota_Z((d\lambda)^n)=n\lambda\wedge(d\lambda)^{n-1}$，限制后得到非零接触体积。Hamilton 场切壳且 $\iota_{X_H}d\lambda=-dH$ 在壳上为零；它与 $\lambda$ 的配对是动能部分的二倍，即 $2(E-V)$，因此
$$
R=\frac{X_H}{2(E-V(x))}.
$$
两个向量场处处同向且缩放因子为正，故具有相同的有向局部积分曲线像。Reeb 时间每单位对应的 Hamilton 时间为 $1/(2(E-V(x)))$；若势能沿轨道变化，则时间参数之间的比例并非常数。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解。** 逆度量矩阵为 $\operatorname{diag}(1,a(x)^{-2})$，所以
$$
H=\tfrac12\left(p_x^2+\frac{p_y^2}{a(x)^2}\right).
$$
由于 $H$ 不依赖 $y$，Hamilton 方程给 $\dot p_y=0$。若这个守恒分量为 $\ell$，在单位壳上 $p_x^2=1-\ell^2/a(x)^2\ge0$，所以只能到达满足 $a(x)\ge|\ell|$ 的位置。这只是能量允许条件，并不说初值所在连通可达区都一定遍历。当 $\ell=0$，$\dot y=0$，$\dot p_x=-\partial_x H=0$，且 $p_x=\pm1$；轨道以单位速度沿 $y$ 常值的 $x$ 坐标圈走。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** 在入射端 $|x|=R$，沿单位 $v$ 解 $|x+tv|^2=R^2$，除去 $t=0$ 的另一个根是 $-2x\cdot v=2R\cos\theta$。按余弦密度取平均，有
$$
\mathbb E[\tau]
=\frac{2R\int_{\rm hem}\cos^2\theta\,dS}{\int_{\rm hem}\cos\theta\,dS}
=\frac{R|S^{n-1}|}{n\,\omega_{n-1}}.
$$
分母为投影球的体积；分子里的平方积分是整球相应坐标平方积分的一半，按旋转对称性和坐标平方和为一，等于 $|S^{n-1}|/(2n)$。因球的面积与体积之比是 $n/R$，这恰是 (21.4)。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 在入口边界取一组正交单位切向量 $e_1,\ldots,e_{n-1}$。它们投到 $v^\perp$ 得到的 $(n-1)$ 维平行多面体体积，等于把未投影的向量与单位 $v$ 一起组成的 $n$ 维平行多面体的体积：将向量中平行于 $v$ 的分量删掉不改行列式。后一体积恰等于 $|\nu\cdot v|$。由凸性，每条经过内部且方向为 $v$ 的平行线与域的交为单个开线段，且端点横截边界（若切于支撑超平面，就不能含有内点），于是存在唯一严格入射端。反之，每个严格入射点均给一条进入内部的平行线；其投影截点 $z\in v^\perp$ 属于内部域的正交投影。结合上述非零面积 Jacobian，入口投影给至该投影域的双向光滑参数化；对不进入内部的平行线令弦长为零。若 $\ell(z)$ 是弦长，平行线上的 Fubini 公式给
$$
\operatorname{vol}(M)=\int_{v^\perp}\ell(z)\,dz
=\int_{\text{严格入口}}\tau(x,v)|\nu_x\cdot v|\,d\operatorname{area}(x).
$$
全程只取一个固定的方向，不需要先平均所有入射角。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 写方向为 $(\cos\theta,\sin\theta)$。$\sin\theta=0$ 时高度恒定，内部轨道不会遇到边界；每个方向圆只有两个这样的方向，所以对乘积密度是零测。其余方向自一个边界走到另一个，所需时间 $\tau=a/|\sin\theta|$。在每个边界上，严格入射占一个开半圆，通量密度是 $|\sin\theta|\,dx\,d\theta$，因而每个分量贡献 $\pi L a$，两个相加为 $2\pi L a$。这正是圆柱面积 $La$ 乘单位方向圆长 $2\pi$。被困的两方向不满足定理 21.2 的逐点假设；此处是另行证明它们零测，并直接积分了其余轨道。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 边界位置固定时，通量在角度上的概率密度为 $\cos\theta/2$，因为 $\int_{-\pi/2}^{\pi/2}\cos\theta\,d\theta=2$，并且它不依赖入口位置。代入 $b=R\sin\theta$，有 $db=R\cos\theta\,d\theta$，所以 $b$ 的密度为 $1/(2R)$。弦长按这个偏移等于 $2\sqrt{R^2-b^2}$，故
$$
\mathbb E[\tau]=\frac{1}{2R}\int_{-R}^R 2\sqrt{R^2-b^2}\,db
=\frac{\pi R}{2}.
$$
积分中的 $2\sqrt{R^2-b^2}$ 是圆盘的一条竖截线长，其在整个偏移区间的积分就是圆盘面积 $\pi R^2$。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 将 $G(x,v)=|x|^2$ 代入，纤维方向积分给常数 $2\pi$，所以
$$
\int_{\partial_-SM}\int_0^\tau |\gamma_w(t)|^2\,dt\,d\eta(w)
=2\pi\int_0^R r^2(2\pi r)\,dr=\pi^2 R^4.
$$
通量总量为 $2\cdot2\pi R=4\pi R$，故每条入射弦的积分期望为 $\pi R^3/4$。在圆盘内按面积均匀抽取一点时，期望值则为 $R^2/2$。第一种抽样所得随机变量为沿弦积分，包含额外的长度量纲，不是每条弦的单位长度平均。以积分期望除以平均弦长 $\pi R/2$，即可得到按面积归一的同一基点平均值。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 第一投影不增加长度，因此到纤维中任何点的距离至少为 $d_B(b,b')$。取底面的最短测地线并全程将第二坐标保持为 $f$，就到达 $(b',f)$，且长度恰为底面距离。水平空间是 $TB\oplus0$，所以任何水平曲线的第二坐标恒定；要水平地到达 $(b',f')$，充要条件为 $f'=f$。一个基本水平场只涉及底面坐标，它与另一基本水平场的括号没有垂直分量，故 $\mathcal A=0$，水平截面在总空间和底面的曲率相等。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** 水平条件是 $dz-x\,dy=0$，故两个提升为 $X=\partial_x$、$Y=\partial_y+x\partial_z$。两者正交单位，且 $[X,Y]=\partial_z$，这也是竖直单位场。因此 $\mathcal A_XY=\frac12\partial_z$，而底面平坦，式（22.4）给总空间的水平曲率 $-3/4$。沿矩形提升时必须满足 $dz=x\,dy$。两条横边 $dy=0$；向上竖边 $x=a$，累加 $ab$；向下竖边 $x=0$，累加零。末端比初始多出 $ab$ 的 $z$ 坐标。底面路径闭合而提升不闭合，恰是水平括号有垂直分量的有限尺度表现。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 底面的任一平面都有一个等距的水平提升，式（22.4）的平方项非负，因此总空间若满足 $K_M\ge k$，便有 $K_B\ge k$。反例中的底面 $\mathbb R^2$ 曲率为零；但固定第一坐标的 $\mathbb H^2$ 切片是积空间中的全测地子流形，其垂直切平面曲率仍为 $-1$。也可直接按积联络计算：在这两个方向上第一因子分量恒零，曲率只由 $\mathbb H^2$ 给出。故即使此例的 $\mathcal A$ 全为零，底面也没量到竖直截面的负曲率。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** 法向量 $n=(a,b)$ 是单位向量；竖直方向为 $n^\perp$，水平方向为 $\mathbb R n$，在水平上 $p$ 的微分把 $tn$ 送到 $t$，是等距。令 $\delta=s-p(m)$，则纤维中任一点可写成 $m+\delta n+w$，其中 $w\perp n$。距 $m$ 的平方是 $\delta^2+|w|^2$，在 $w=0$ 唯一极小。最近点为 $m+\delta n$，水平路径可取 $m+t\delta n$（$0\le t\le1$），投影是从 $p(m)$ 到 $s$ 的直线。若 $w\ne0$，再加出正的平方项，因此任意纤维点并不能维持这个距离。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 若底面维数至少为二，每对正交单位水平向量的曲率相等使（22.4）中的平方项为零。由（22.1）的双线性与反对称性，这足以使 $\mathcal A_XY=0$ 对所有水平向量成立，等价于括号没有垂直分量。Frobenius 定理于是给水平积分子流形。反向若可积，水平场括号保持水平，故 $\mathcal A=0$，曲率公式给相等。底面维数一时并没有二维平面要比较；秩一的光滑水平分布局部由非零光滑场 $X$ 生成，$[fX,gX]=(fX(g)-gX(f))X$，故括号闭合且可积。底流形维数为零时水平分布为零，亦自动可积。在这两种情形中，水平截面曲率的比较为空命题，不构成反例。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** 单位球面两点的距离为实内积的反余弦。从 $z$ 到 $e^{i\theta}w$ 的实内积是 $\operatorname{Re}(e^{i\theta}z^*w)$，在可选相位中最大值为 $|z^*w|$，因此距离下确界为 $\arccos|z^*w|$，并能取到。另一方面，
$$
\langle p(z),p(w)\rangle=\tfrac12\bigl(|z^*w|^2-\tfrac12\bigr).
$$
底球半径为 $1/2$，两位置的中心角余弦是上式除以 $1/4$，即 $2|z^*w|^2-1$。由于 $|z^*w|\in[0,1]$，中心角正好为 $2\arccos|z^*w|$，乘底球半径即为相同距离。这独立核对了一般距离到纤维公式在圆 Hopf 模型中的具体值。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** 式（23.6）是水平读数 $4-3\varepsilon^2$ 与混合读数 $\varepsilon^2$ 的凸组合，两个端点都能由相应平面取到。依序代入：
$$
\begin{array}{c|cc}
\varepsilon & K_{\min}&K_{\max}\\\hline
1/2&1/4\ \text{混合}&13/4\ \text{水平}\\
1&1\ \text{任意}&1\ \text{任意}\\
\sqrt{4/3}&0\ \text{水平}&4/3\ \text{混合}\\
2&-8\ \text{水平}&4\ \text{混合}
\end{array}
$$
当 $\varepsilon<1$ 时，水平截面曲率较大；当尺度超过 $1$ 时，水平截面曲率较小。二者大小关系发生改变的阈值并非水平曲率的零点。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** $\Omega=k\,dx\wedge dy$，故欧氏正交坐标下 $J\partial_x=k\partial_y$、$J\partial_y=-k\partial_x$。于是对单位水平向量 $|Jx|=|k|$，水平单位对的 $\Omega$ 值绝对值也为 $|k|$。由（23.3），水平截面为 $-3\varepsilon^2 k^2/4$，任一混合截面为 $\varepsilon^2 k^2/4$。$k\ne0$ 时二者一个负一个正，因此底面的零曲率没有禁止总空间出现曲率；真正引入曲率的是连接限制下的垂直括号。$k=0$ 时度量是平面和半径 $\varepsilon$ 的圆的积，才处处平坦。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** 选圆三球度量的一组正交标架，其中两个向量水平，第三个沿纤维。新度量中两条水平长度仍为一，竖直长度变为 $\varepsilon$，故体积元为标准球面体积元乘 $\varepsilon$。单位三球面的体积为 $2\pi^2$：以 $z=(\cos\chi\,e^{i\theta},\sin\chi\,e^{i\varphi})$，$0<\chi<\pi/2$ 参数化，度量为 $d\chi^2+\cos^2\chi\,d\theta^2+\sin^2\chi\,d\varphi^2$，对两个角周期及 $\chi$ 积分得 $(2\pi)^2\int_0^{\pi/2}\cos\chi\sin\chi\,d\chi=2\pi^2$，遗漏的两条圆为零体积集。故新体积为 $2\pi^2\varepsilon$。也可在主圆丛的局部平凡化中取 $\eta=d\theta+\beta$，其中 $\beta$ 是底面一形式。水平度量为 $p^*h$，以其局部正交单位对偶标架及 $\varepsilon\eta$ 为总空间正交单位对偶标架，顶次体积形式的绝对值为 $\varepsilon|p^*dA_h\wedge\eta|=\varepsilon|p^*dA_h\wedge d\theta|$，因二阶底面面积形式与底面一形式的楔积为零。故对每根圆纤维先积分，再在底面按面积积分。底球半径 $1/2$，面积 $4\pi(1/2)^2=\pi$；每纤维圆参数周期 $2\pi$，速度为 $\varepsilon$，周长 $2\pi\varepsilon$。乘积再给 $2\pi^2\varepsilon$。两种做法的区别只在先量总空间还是先沿纤维积分。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** 曲率二次型在水平及两个混合二向量方向上对角化，故 Ricci 在 $X,Y,Z$ 标架中亦为对角形式。水平 Ricci 值为 $K(X,Y)+K(X,Z)=4-2\varepsilon^2$，沿 $Y$ 的值相同；竖直 Ricci 值为 $K(Z,X)+K(Z,Y)=2\varepsilon^2$。求和得标量曲率 $8-2\varepsilon^2$。因 $\varepsilon>0$，Ricci 正定当且仅当 $\varepsilon^2<2$；水平截面曲率为负当且仅当 $\varepsilon^2>4/3$。故所求范围为 $\sqrt{4/3}<\varepsilon<\sqrt2$。该现象源于 Ricci 曲率是多个截面曲率的收缩，正的混合截面曲率可使该收缩保持为正。

</div>

## 第二十四章

<div data-mb-solution="ch24-sol01" data-mb-for="ch24-ex01">

**解。** 若 $\omega$ 为常值，则 $W,H,\Delta_g\omega$ 均为零，由式（24.1）得两联络相同，故作为 $(1,3)$ 型张量的曲率不变。式（24.2）给 $\widetilde K=e^{-2c}K$。Ricci 双线性形式由式（24.3）保持不变，但 $\widetilde g^{-1}=e^{-2c}g^{-1}$，故升指标所得 Ricci 算子乘以 $e^{-2c}$，其迹即标量曲率亦乘以 $e^{-2c}$。双线性形式与其升指标算子的不同变换律由所用度量不同所致。

</div>

<div data-mb-solution="ch24-sol02" data-mb-for="ch24-ex02">

**解。** 平面旧曲率为零，$\Delta_g(ax+by)=0$，故式（24.4）给 $\widetilde K=0$。以 $z=x+iy$、$\zeta=a-ib\ne0$，设 $F(z)=e^{\zeta z}/\zeta$。它的复导数为 $e^{\zeta z}$，绝对值为 $e^{ax+by}$，所以把欧氏度量拉回得到 $e^{2(ax+by)}(dx^2+dy^2)$。导数处处非零，从而局部等距。在全平面上有 $F(z+2\pi i/\zeta)=F(z)$，两个参数点不同，故该局部等距并非全局单射。若将定义域限制为某个开子域，是否单射取决于该域是否含有不同但相差非零周期的点，不能仅由局部平直性断言。

</div>

<div data-mb-solution="ch24-sol03" data-mb-for="ch24-ex03">

**解。** 旧度量是平度量，$\omega=-\log x_n$ 有 $H=d\omega\otimes d\omega=x_n^{-2}dx_n^2$，并且 $\Delta_g\omega=|W|^2=x_n^{-2}$。式（24.3）给
$$
\widetilde{\operatorname{Ric}}=-(n-1)x_n^{-2}g=-(n-1)\widetilde g,\qquad
\widetilde{\operatorname{Scal}}=-n(n-1).
$$
另一种算法是对每个新单位向量，Ricci 值等于包含这个向量的 $n-1$ 个正交截面曲率之和，即 $-(n-1)$；再对整个新单位基取迹，正好给 $-n(n-1)$。二者都说明要以新度量而非旧度量给 Ricci 取迹。

</div>

<div data-mb-solution="ch24-sol04" data-mb-for="ch24-ex04">

**解。** $W=f'e_1$，Hessian 只在 $(e_1,e_1)$ 位置有 $f''$。故
$$
\widetilde K_{12}=\widetilde K_{13}=-e^{-2f}f'',
\qquad \widetilde K_{23}=-e^{-2f}(f')^2.
$$
按新度量归一的坐标平面与原坐标平面相同，因此标量曲率是三项之和的两倍，即 $-2e^{-2f}(2f''+(f')^2)$。若 $f''=0$、$f'\ne0$，两个包含梯度方向的坐标截面仍平直，因为方向导数平方正好抵消梯度平方；与梯度垂直的截面为负。

</div>

<div data-mb-solution="ch24-sol05" data-mb-for="ch24-ex05">

**解。** 旧曲率为零，$\Delta_g\omega=4a$。由式（24.4），$\widetilde K\,dA_{\widetilde g}=-4a\,dx\,dy$，所以新总曲率为 $-4\pi a$。沿半径 $1$ 的圆周，旧度量外法向导数 $\partial_\nu\omega=2a$，其积分为 $4\pi a$，再带曲率公式里的负号同样得到 $-4\pi a$。关键是这里散度定理给出了非零边界项（若 $a\ne0$），不能使用“无边界时积分为零”的结论。

</div>

## 第二十五章

<div data-mb-solution="ch25-sol01" data-mb-for="ch25-ex01">

**解。** 设原度量体积为 $V$。由 $\Delta_g c=0$ 及式（25.1），得 $S_{g_c}=c^{-(p-1)}Sc=S c^{-4/(n-2)}$，总体积为 $c^pV$。分子 $E_g(c)=S c^2 V$，分母为 $(c^p V)^{2/p}=c^2V^{2/p}$，故 $\mathcal Y_g(c)=S V^{1-2/p}=S V^{2/n}$。归一化泛函不依赖整体尺度，但标量曲率本身一般并不保持不变。

</div>

<div data-mb-solution="ch25-sol02" data-mb-for="ch25-ex02">

**解。** 约束导数 $I_g'(u)[\varphi]=p\int u^{p-1}\varphi\,dV_g$ 不为零：取 $\varphi=u$ 给 $p$。紧性与 $u>0$ 保证对充分小的正负 $\varepsilon$ 变分仍为正。每个使约束导数为零的光滑方向都可通过曲线
$$
\varepsilon\longmapsto I_g(u+\varepsilon\varphi)^{-1/p}(u+\varepsilon\varphi)
$$
实现，且曲线在零处的速度为 $\varphi$。于是对这些方向 $E_g'(u)$ 都为零，它作为线性泛函必为 $I_g'(u)$ 的一个倍数 $\eta$；这也可通过从任意 $\varphi$ 中减去适当倍数的 $u$ 验证。取 $\varphi=u$，得到 $2E_g(u)=\eta p$。由 $E'_g(u)=\eta I'_g(u)$，对任一光滑 $\varphi$ 有 $\int_M(2L_gu-\eta p\,u^{p-1})\varphi\,dV_g=0$；取残差本身为测试函数，故 $2L_gu=\eta p\,u^{p-1}$，即式（25.3）在单位体积下的 $\lambda=E_g(u)$，而对 $I_g=1$ 约束选用的乘子为 $\eta=2E_g(u)/p$。

</div>

<div data-mb-solution="ch25-sol03" data-mb-for="ch25-ex03">

**解。** 平坦环面满足 $S_g=0$，故方程化为 $-a_n\Delta_g u=\lambda u^{p-1}$。在无边界环面上积分，左侧为零，而 $\int u^{p-1}\,dV_g>0$，故 $\lambda=0$。将 $\Delta_g u=0$ 乘以 $u$ 并分部积分，得到 $\int|\nabla u|^2\,dV_g=0$。由环面连通性，$u$ 必为常数。该结论使用闭流形的全局积分条件。

</div>

<div data-mb-solution="ch25-sol04" data-mb-for="ch25-ex04">

**解。** 函数及梯度在紧集上光滑有界。于无穷远有 $u(x)=O(|x|^{2-n})$、$\nabla u(x)=O(|x|^{1-n})$；极坐标下两积分的径向被积函数分别为 $O(r^{-n-1})$ 及 $O(r^{1-n})$，故在 $n\ge3$ 时均可积。记 $k=(n-2)/2$。令 $y=\sigma x$，两积分的缩放因子分别为 $\sigma^{kp-n}=1$ 与 $\sigma^{2(k+1)-n}=1$。进一步
$$
-a_n\Delta u_\sigma(x)
=\sigma^{k+2}n(n-1)u(\sigma x)^{p-1}
=n(n-1)u_\sigma(x)^{p-1},
$$
因为 $k(p-1)=k+2$。这也显示同一个临界指数同时配平了方程和两个积分。

</div>

<div data-mb-solution="ch25-sol05" data-mb-for="ch25-ex05">

**解。** 固定 $x\ne0$，有 $u_\sigma(x)=2^k\sigma^k(1+\sigma^2|x|^2)^{-k}=O(\sigma^{-k})\to0$，因此几乎处处趋于零。对任意趋于无穷的序列 $\sigma_j$，若存在强 $L^p$ 收敛子列，其极限记为 $w$，可再选子列使 $\|u_{\sigma_{j_\ell}}-w\|_p^p\le2^{-\ell}$；由 Tonelli 定理，逐点误差的 $p$ 次方之和几乎处处有限，从而得到几乎处处收敛；故强极限只能为零。但第4题表明各函数的 $L^p$ 范数等于同一正数，因而不能强收敛到零。固定临界 $L^p$ 积分，甚至同时固定梯度平方积分，仍不足以排除集中。此例说明欧氏模型中的非紧性，并不直接断言任意闭流形上极小序列的性质。

</div>


## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解 26.1。** 由定理 26.1，$A=0$、$B=b$，所以曲率为 $-|b|^2$。若 $y$ 在边界上，沿内法线取 $x(t)=y+t b/|b|$（$t>0$），有 $v(x(t))=t|b|$，而欧氏速率为 $1$。从 $t=\varepsilon$ 到固定 $t=t_0$ 的新长度是 $|b|^{-1}\log(t_0/\varepsilon)$，趋向边界时发散。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解 26.2。** 这里 $A=1/(2R^2),C=1/2,B=0$，所以 $K=1/R^2$。记第二十五章的逆球极映射为 $\iota:\mathbb R^n\to S^n$，其局部长度倍率是 $2/(1+|x|^2)$。用 $x\mapsto R\iota(x/R)$ 参数化半径为 $R$ 的圆球去一极点，输入缩放 $1/R$ 与目标缩放 $R$ 抵消，余下倍率 $2/(1+r^2/R^2)=1/v$。径向长度为
$$
\int_0^\infty \frac{2\,dr}{1+r^2/R^2}=\pi R.
$$
趋于坐标无穷远的径向射线对应球面上距起点有限距离的另一极点，该点不属于现有坐标域。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解 26.3。** 假设全空间上有常截面曲率且 $v>0$。由定理 26.1，$v=A|x|^2+B\cdot x+C$。$A<0$ 沿射线远去会使 $v$ 变负；$A=0$ 时 $B\ne0$ 也会沿 $-B$ 方向变负。所以 $A=0$ 只能有 $B=0,C>0$，此时度量为常数倍的欧氏度量，曲率为零且完整。若 $A>0$，配方给
$$
v(x)=A|x-c|^2+D,\quad c=-B/(2A),\quad D=C-|B|^2/(4A)>0 .
$$
于是 $K=4AD>0$，且从 $c$ 出发的径向射线到无穷远只有有限长度 $\int_0^\infty (A r^2+D)^{-1}dr=\pi/(2\sqrt{AD})$。沿该径向射线取半径趋于无穷的点列，由积分尾部长度趋零知它在新距离下为 Cauchy 列，而新度量诱导的局部拓扑仍是通常的欧氏拓扑，故它不能在全空间收敛。这种正曲率度量不完整。全空间内既完整又有常截面曲率的正尺度只有常数。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解 26.4。** 穿孔空间在 $n\ge3$ 时连通。若 $F$ 是（26.3）的第二类，反演中心须在定义域之外，只能取 $c_0$。但
$$
|F(x)|\ge \frac s{|x-c_0|}-|b|
$$
在穿孔邻域无界，与假设冲突。故只能是第一类。若不要求有界，中心为 $c_0$ 的反演本身就是一个满足其余假设而不是相似变换的例子。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解 26.5。** 展开内积，
$$
|I(x)-I(y)|^2
=\frac{1}{|x|^2}+\frac{1}{|y|^2}
-\frac{2\,x\cdot y}{|x|^2|y|^2}
=\frac{|x-y|^2}{|x|^2|y|^2}.
$$
取非负平方根便得结论，其中 $x=y$ 也包括在内。$DI=|x|^{-2}(I-2u\otimes u)$ 的括号在径向特征值为 $-1$、在垂直方向全为 $+1$，故反演逆转取向。每个向量的长度倍率均为 $|x|^{-2}$；这也可由两点公式令 $y\to x$ 复核。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解 27.1。** $n=4$ 时 $\alpha=1$，由（27.3），$\beta=12/(4\cdot4\cdot3)=1/4$，故 $u=(1+r^2/4)^{-1}$。倒数尺度 $v=u^{-1}=1+r^2/4$，由（26.2）曲率是 $4\cdot(1/4)\cdot1=1$。径向长度因子是 $u^{1/\alpha}=u$，因为 $\alpha=1$，积分为
$$
\int_0^\infty \frac{dr}{1+r^2/4}=2\int_0^\infty\frac{ds}{1+s^2}=\pi .
$$

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解 27.2。** 此时 $\alpha=1/2,\ \beta=-6/(4\cdot3\cdot2)=-1/4$，所以 $u(r)=(1-r^2/4)^{-1/2}$，最大球为 $r<2$。新长度因子为 $u^{1/\alpha}=(1-r^2/4)^{-1}$。对一条 $r(t)\to2$ 的分段光滑曲线，取靠近边界的一段使 $r(t)>0$，有 $|r'(t)|\le|\gamma'(t)|$。从某时刻到后续任一时刻的新长度，至少是
$$
\left|\int \frac{r'(t)}{1-r(t)^2/4}\,dt\right|
=\left|2\operatorname{arctanh}(r(t)/2)-2\operatorname{arctanh}(r(t_0)/2)\right|.
$$
当半径趋于二时右侧无界，所以没有有限长度的边界路径。这里不要求曲线的半径沿途单调。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解 27.3。** 取 $n=4$ 则 $\alpha=1,q=3,a_n=6$，所以 $\kappa=\Lambda/6$。一个正常数解必须满足 $-v+\kappa v^3=0$，唯一值是 $v_c=\kappa^{-1/2}$。式（27.5）变成 $\kappa^{-1}(dt^2+g_{S^3})$。轴向参与的三个坐标平面截面曲率为零，球中另外三个面各是 $\kappa$；标量曲率把所有不计顺序的正交坐标平面曲率之和乘二，所以为 $6\kappa=\Lambda$。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解 27.4。** 为区别于（27.4）的圆柱因子 $v(t)$，记倒数长度尺度为 $f(x)=u(|x|)^{-1/\alpha}=r\,v(\log r)^{-1/\alpha}$。命题给 $0<v_-\le v\le v_+$，所以 $f/r$ 始终有正的下界与有限上界，且 $f\to0$ 当 $r\downarrow0$。若截面曲率恒定，定理 26.1 在连通的穿孔空间给 $f=A|x|^2+B\cdot x+C$。径向性要求 $B=0$（比较 $x$ 与 $-x$），而趋零要求 $C=0$。这会使 $f/r=Ar$ 趋零，与正下界矛盾。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解 27.5。** 对光滑径向解，体积元是 $u^{n/\alpha}dx$。因为 $\beta>0$，远处 $u(r)$ 是常数乘 $r^{-2\alpha}$ 的渐近量，故在极坐标中径向体积因子是常数乘 $r^{-n-1}$ 的渐近量，可积。在原点 $u$ 有界正，径向因子为 $O(r^{n-1})$，也可积；所以总容积有限。周期度量的体积元为 $v(t)^{n/\alpha}dt\,dV_{S^{n-1}}$。因为 $v(t)\ge v_->0$，每个单位长度的轴段包含的体积有统一正下界，总轴长为无穷，故总体积无穷。

</div>

## 第二十八章　射影等价与仿射换钟

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

对角项给出 $\psi(e_1)=1,\psi(e_2)=-2$，故 $\psi=dx^1-2dx^2$。原交叉项正为 $\psi(e_2)e_1+\psi(e_1)e_2$，因此属于纯迹射影差。改动后取 $v=e_1+e_2$，得 $A(v,v)=(2-2)e_1+(2-4)e_2=-2e_2$；它与 $v$ 不平行，故由定理 28.2 知两联络不再射影等价。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

沿这条曲线 $\psi(\dot\gamma)=\lambda$，故 $s''=2\lambda s'$。用两个初值求得 $s(t)=(e^{2\lambda t}-1)/(2\lambda)$。若 $\lambda>0$，当 $t\to-\infty$ 时 $s\to-1/(2\lambda)$；若 $\lambda<0$，当 $t\to+\infty$ 时 $s\to-1/(2\lambda)$ 为有限上端。在有限仿射时间内，曲线相应点离开每个紧集，不能连续延拓到 $\mathbb R^n$ 的某个点，更不能延为仿射测地线，所以新联络不完备。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

密度比 $J\equiv1$ 给 $\psi=0$，代入 (28.1) 即联络相同。在平面可取 $g=dx^2+dy^2$，$\widehat g=4dx^2+\tfrac14dy^2$。它们的矩阵行列式都为一，密度一样；系数都恒定，故都共享标准平坦联络。但沿 $x$ 方向的单位向量在两套度量中的长度分别为一和二，度量确实不同。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

定义 $\widehat\nabla_XY=\nabla_XY+x\,dy(X)Y+x\,dy(Y)X$。该差张量对称，故新联络无挠；由定理 28.2 知其与 $\nabla$ 射影等价。若在某非空开集上它是度量 $\widehat g$ 的 Levi-Civita 联络，则和欧氏度量比较，由 (28.2) 知相应差一形式必为闭形式。然而 $d\psi=dx\wedge dy$ 处处非零，矛盾。一般无挠联络的纯迹差一形式不一定闭合。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

令 $z=(x,y)$、$D(z)=1+x$。沿任一直线 $z(t)=z_0+tv$，$D(z(t))=D_0+t v_x$，于是
$$
 \Phi(z(t))-\Phi(z_0)
 =\frac{t}{D_0(D_0+t v_x)}(D_0v-v_xz_0).
$$
右侧仅改变同一固定方向的系数；此方向非零，因为 $\Phi$ 的导数可逆（其行列式为 $D^{-3}>0$），故正则直线段仍映为正则直线段。$\Phi$ 的逆在像半平面第一坐标 $u<1$ 上为 $(u,v)\mapsto(u/(1-u),v/(1-u))$，同样沿直线。因此拉回的欧氏路线也是原来所有局部直线。导数矩阵为 $\left(\begin{smallmatrix}D^{-2}&0\\-yD^{-2}&D^{-1}\end{smallmatrix}\right)$，体积比 $J=D^{-3}$，故在 $n=2$ 中 $\psi=-d\log D=-dx/(1+x)$。在 $(1,0)$，两个坐标方向经 $\Phi$ 的长度分别缩为 $1/4,1/2$，比例不一致，因而不保角。

</div>

## 第二十九章　Beltrami 定理与常曲率直线图

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

在该点 $D=1+2r^2$，径向是 $x$ 轴方向，横向是 $y$ 轴方向，故 $g_{11}=D^{-2}$、$g_{22}=D^{-1}$、$g_{12}=0$。$B=-2g$ 给 $B_{11}=-2D^{-2}, B_{22}=-2D^{-1}, B_{12}=0$。按 (29.2)，$R(\partial_x,\partial_y)\partial_y=(2/D)\partial_x$。用 $g$ 与 $\partial_x$ 配对给 $2D^{-3}$，除以二方向的面积平方 $D^{-3}$，得截面曲率二。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

径向长度为 $L(r)=\int_0^r (1+Ku^2)^{-1}\,du$。若 $K>0$，它为 $K^{-1/2}\arctan(\sqrt K r)$，在 $r\to\infty$ 时趋于 $\pi/(2\sqrt K)$；沿射线趋于无穷远的序列因径向尾长趋零而为 Cauchy，但不在坐标域收敛。若 $K=0$，$L(r)=r$。若 $K=-\kappa^2<0$，$L(r)=(2\kappa)^{-1}\log((1+\kappa r)/(1-\kappa r))$，靠近 $r=1/\kappa$ 时发散。

在负曲率模型，对任意分段光滑曲线，速度的度量范数至少是径向速度的绝对值除以 $D$；积分给长度不小于两端 $L(|x|)$ 的差的绝对值。于是距原点有界的集合不会靠近边界。又因 $D\le1$，度量范数至少为欧氏范数；任何度量 Cauchy 序列都是欧氏 Cauchy，且其极限已由前一条保证落在开球内。在极限点附近，度量范数也由一个常数倍的欧氏范数控制，故度量下同样收敛。至此证明完备。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

它有纯迹差，因此同路线；而常系数 $\psi$ 闭使引理 29.1 适用。具体有 $B=-a^2dx^1\otimes dx^1$，在每一点都是秩一。若联络来自正定度量，那么定理 29.2 证明的逐点斜自伴性必给 $B=-Kg$。右边在 $K=0$ 时秩零，在 $K\ne0$ 时秩 $n$，二者均不为一，因为 $n\ge2$。故不存在这样的度量，闭性只是必要条件之一。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

代入 (29.3) 得
$$
 |v|_{g_K}^2=\frac{D(t)|v|^2-K(x(t)\cdot v)^2}{D(t)^2}.
$$
分子的一次项与二次项均相消，故等于 $C_0=(1+K|x_0|^2)|v|^2-K(x_0\cdot v)^2$；由度量的正定性知该常数在所取弦上为正。故弧长速度为 $\sqrt{C_0}/D(t)$。另一方面，由径向与横向特征值计算度量行列式为 $D^{-(n+1)}$（原点亦成立），与欧氏密度之比为 $D^{-(n+1)/2}$。由 (28.2) 导出的仿射参数公式知 $s'(t)$ 正比于 $D^{-1}$，与弧长速度一致至正常数因子。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

因为 $|x|^2+R_0^2=R_0^2D$，像的欧氏范数恒为 $R_0$、末坐标为正；用沿球心的射线与超平面末坐标 $R_0$ 交即可逆回。微分为
$$
 d\Phi_x(v)=D^{-1/2}(v,0)-K(x\cdot v)D^{-3/2}(x,R_0).
$$
两微分的欧氏内积中，两个交叉项合为 $-2K(x\cdot v)(x\cdot w)/D^2$，末项为 $K(x\cdot v)(x\cdot w)/D^2$，故总和正是 (29.3)。球的测地线是大圆，其所在的过球心二平面若该大圆与开上半球相交，则其过球心二平面上的末坐标线性函数非零，故与末坐标 $R_0$ 的超平面相交成一条仿射直线。逆投影就是取这个交点，故测地线在 $x$ 坐标中为直线段。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

由外微分及散度公式，
$$
d\alpha=(y^2-x^2)\,dx\wedge dy,\qquad
\delta\alpha=-4xy.
$$
因此 $d\delta\alpha=-4y\,dx-4x\,dy$。对 $q\,dx\wedge dy$，式 (30.1) 给 $\delta(q\,dx\wedge dy)=q_y\,dx-q_x\,dy$，代入 $q=y^2-x^2$ 得 $2y\,dx+2x\,dy$。相加为 $\Delta_H\alpha=-2y\,dx-2x\,dy$。逐分量取负欧氏 Laplace，$(\partial_x^2+\partial_y^2)(x^2y)=2y$，$(\partial_x^2+\partial_y^2)(xy^2)=2x$，所以一致。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

球面度量为 $r^2(d\theta^2+\sin^2\theta\,d\phi^2)$。对不依赖 $\phi$ 的函数，
$$
\Delta_0 f=-\frac1{r^2\sin\theta}\partial_\theta(\sin\theta\,\partial_\theta f)
=-\frac1{r^2\sin\theta}\partial_\theta(-r\sin^2\theta)
=\frac{2}{r^2}f .
$$
计算先在极点以外完成，两边光滑，故在极点也成立。因 $d^2=0$，$\Delta_H(df)=d\delta df=d(\Delta_0 f)=(2/r^2)df$。$df$ 确实闭，但其余微分 $\delta df=(2/r^2)f$ 不是零函数，所以非零 $df$ 是正特征值的一形式，不属于调和空间。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

沿第 $j$ 个坐标圆 $s\mapsto [0,\ldots,s,\ldots,0]$（$0\le s\le1$）积分，只有 $dx_j$ 贡献 $1$，所以 $\int\alpha=a_j$。一个单值函数的全微分沿任一闭曲线积分为零，故恰当要求每个 $a_j=0$，反过来零形式当然恰当。平坦环面的 Ricci 恒零，由推论 30.2，调和一形式必平行。提升到 $\mathbb R^n$ 的常标架中，平行方程是所有系数的各方向偏导数为零，故系数全常数；这些形式又确实下降并调和。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

黎曼积的 Levi-Civita 联络及 Ricci 张量均按因子分块：在 $S_r^2$ 方向上为 $r^{-2}g$，在 $T^2$ 方向上为零。由 (30.3)，任意调和一形式处处平行，且 $\operatorname{Ric}(\alpha^\sharp,\alpha^\sharp)$ 处处为零，因此其球面分量恒为零。余下分量是两个环面平行基一形式的线性组合，由整体平行性知系数沿两因子均为常数。反之，从环面投影拉回的两基形式确为平行形式，故该空间为二者的二维线性张成。每点有两个正 Ricci 特征方向和两个零特征方向；Ricci 在任何点均非正定，因此不满足推论 30.2 中调和一形式空间为零的充分条件。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

对 $f$ 分部积分得 $\|df\|^2_{L^2}=\lambda\|f\|^2_{L^2}$。由本章流形的连通性及 $f$ 非常数，知 $df$ 不恒为零，左边严格正，故 $\lambda>0$，可在后续估计中约去该因子。对 $\alpha=df$ 有 $d\alpha=0,\delta\alpha=\lambda f$、$\nabla\alpha=\operatorname{Hess} f$。迹为 $-\lambda f$，由对称矩阵特征值的 Cauchy 不等式，
$$
\lambda^2\|f\|^2_{L^2}
\ge \tfrac1n\lambda^2\|f\|^2_{L^2}+\kappa\lambda\|f\|^2_{L^2}.
$$
移项得 $\lambda\ge n\kappa/(n-1)$。在圆二球上 $\kappa=1/r^2$，高度的特征值为 $2/r^2$，恰等于右边；同时等号也体现于 Hessian：高度的梯度是环境常向量 $e_z$ 在切空间的投影 $e_z-(f/r^2)q$，对切方向求导再投影，得到 $\operatorname{Hess} f=-(f/r^2)g$。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

记 $e_\theta=r^{-1}\partial_\theta,\ e_\phi=(r\sin\theta)^{-1}\partial_\phi$，则 $X=r\sin\theta\,e_\phi$。由度量 $r^2(d\theta^2+\sin^2\theta\,d\phi^2)$ 的联络，$\nabla_{e_\theta}e_\phi=0$，$\nabla_{e_\phi}e_\phi=-(\cot\theta/r)e_\theta$。于是
$$
\nabla_{e_\theta}X=\cos\theta\,e_\phi,\qquad
\nabla_{e_\phi}X=-\cos\theta\,e_\theta.
$$
两式在极点以外的正交标架中成立；两个范数平方作为光滑标量可延拓至极点，且极点不影响积分。故 $|\nabla X|^2=2\cos^2\theta$，而 $\operatorname{Ric}(X,X)=r^{-2}|X|^2=\sin^2\theta$。用 $r^2\sin\theta\,d\theta\,d\phi$ 积分，第一项给 $4\pi r^2\int_0^\pi\cos^2\theta\sin\theta\,d\theta=8\pi r^2/3$，第二项给 $2\pi r^2\int_0^\pi\sin^3\theta\,d\theta=8\pi r^2/3$。例如赤道上两点态值分别为零和一，不相等。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

平坦环面 $T^2$ 的 Ricci 恒为零，由 (31.3) 知任意 Killing 场均平行。将其提升至 $\mathbb R^2$，在平坦坐标中必为常向量场，故其流为平移；反之，这些场均可下降到环面。平面旋转场在 $(x+1,y)$ 处比在 $(x,y)$ 处增加 $\partial_y$，在 $(x,y+1)$ 处则减少 $\partial_x$。盖变换的微分在常标架中为恒等，故可下降的向量场必须在整数平移下具有相同分量；上述旋转场不满足该条件。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

积度量的 Ricci 张量在 $N$ 方向负定，在环面方向为零，故整体非正。由推论 31.2，Killing 场必平行，且其 $N$ 分量处处为零：若该分量非零，则 $\operatorname{Ric}(X,X)$ 为负，与推论证明中的点态零式矛盾。另一分量是在两因子上均具有常系数的环面平行场。反之，从环面提升的常向量场产生积上的平移等距变换，故 Killing 场空间恰为这一 $k$ 维空间。当 $k>0$ 时，该空间中的向量场取值于 Ricci 张量的零空间，$N$ 上的负定性不能排除这些非零 Killing 场。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

若 $\alpha$ 在闭流形上调和，则由 Hodge 能量恒等式知 $d\alpha=\delta\alpha=0$。Killing 条件使 $\nabla\alpha$ 斜对称，而 $d\alpha=0$ 使其对称，故 $\nabla\alpha=0$，无须 Ricci 符号条件。平坦环面上的 $dx$ 及其度量对偶 $\partial_x$ 同时满足这两个条件；圆二球上的非零旋转 Killing 场的度量对偶不调和，因为该球面不存在非零调和一形式。开流形上仅有点态方程则不足：欧氏平面上的一形式 $-y\,dx+x\,dy$ 具有线性系数，故 $\Delta_H\alpha=0$，且它是旋转 Killing 场的度量对偶，但其协变导数非零（并且 $d\alpha=2\,dx\wedge dy$）。此处的关键差异在于闭流形上的积分恒等式。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

例题 31.4 已给出从斜对称矩阵到 Killing 场的线性单射，源维数与 (31.4) 的上界相同，所以它也是满射。取值在 $p$ 为零，恰是 $Ap=0$。由 $A$ 斜对称，条件 $Ap=0$ 保证 $A$ 保存 $p^\perp$；反之在 $p^\perp$ 上的任一斜对称映射，以在 $\mathbb Rp$ 上为零的方式延拓即可。因此维数是 $n(n-1)/2$。对任意切向 $v$，环境导数为 $Av$；其沿 $p$ 分量是 $g_{\rm Eucl}(Av,p)=-g_{\rm Eucl}(v,Ap)=0$，已经切于球面，所以 $(\nabla_vX_A)_p=Av$。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解 32.1。** 写 $(u,w)=(u_-,-\kappa u_-)+(u_+,\kappa u_+)$，等价于 $u_-+u_+=u$ 和 $-u_-+u_+=w/\kappa$。加减两式得 $u_\pm=(u\pm w/\kappa)/2$，唯一性也由此可见。两个分量仍与初速度垂直。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解 32.2。** 由 $u_+=u_-=u/2$，得 $Y(t)=\cosh(\kappa t)P_tu$，$D_tY(t)=\kappa\sinh(\kappa t)P_tu$。尽管 $D_tY(0)=0$，这只是两个指数项的初始导数相消，并非正指数项为零。若要求初始数据属于稳定子空间，须有 $w=-\kappa u$，而非 $w=0$。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解 32.3。** 单位法向可取定向切平面中将速度正向旋转四分之一周所得的向量；Levi-Civita 联络保持度量及定向面积形式，故与正向四分之一周旋转算子交换，从而该法向沿测地线平行。周期测地线的速度也按周期返回（而不只是位置返回），因此在周期末该法向返回原向量。故 (32.3) 两条不变线的乘子分别为 $e^{-\kappa L}$ 和 $e^{\kappa L}$；流方向的向量 $(v,0)$ 在 $d\phi_L$ 下不变，乘子为一。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解 32.4。** 第一阶项相消后，
$$
\mathcal W'=\langle Y,D_t^2Z\rangle-\langle D_t^2Y,Z\rangle
=-\langle Y,R(Z,\dot\gamma)\dot\gamma\rangle
 +\langle R(Y,\dot\gamma)\dot\gamma,Z\rangle=0 .
$$
最后由曲率算子自伴。稳定、稳定的配对为
$\langle u,-\kappa u'\rangle-\langle-\kappa u,u'\rangle=0$；稳定、不稳定则为 $2\kappa\langle u,u'\rangle$。后一个表达式沿流不变，因为两种指数因子相乘为一、平行移动保内积。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解 32.5。** 取反不换起点，故水平分量仍为 $u$；初速度族整体乘负一，故竖直导数改为 $-w$。以反速度出发的测地线就是原线的反参数，比较其位置与速度即得 $R\phi_t R=\phi_{-t}$。斜率 $w=\pm\kappa u$ 随之换号，所以稳定线与不稳定线互换。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**解 33.1。** $c(T)=\cosh(\kappa T)$，$d(T)=\sinh(\kappa T)/\kappa$，于是 $s_T=-\kappa\coth(\kappa T)$、$s_-=-\kappa$，差为 $\kappa(\coth(\kappa T)-1)$。当 $a=b=\kappa$ 时，(33.5) 的上界对每个 $T>0$ 都等于真实误差，所以恰为锐利。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**解 33.2。** 利用 $a(\coth(aT)-1)=2a/(e^{2aT}-1)$，只需
$$
T\ge \frac1{2a}\log\left(1+\frac{2a}{\varepsilon}\right).
$$
这个时间只取决于负曲率的绝对值下界参数 $a$（$-K\ge a^2$） 和目标斜率误差；实际路径的曲率更负时，所需时长可能更小。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**解 33.3。** 两条线分别由 $(1,s_-)$ 与 $(1,s_+)$ 生成，横截坐标的标准 Euclidean 范数就是 Sasaki 范数。夹角的正弦是行列式绝对值除以两范数：
$$
\sin\gamma=\frac{|s_+-s_-|}{\sqrt{1+s_-^2}\sqrt{1+s_+^2}}\ge\frac{2a}{1+b^2}>0 .
$$
因此两条线之间的夹角具有一致非退化下界。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**解 33.4。** 此时 $c(t)=1,d(t)=t$，所以 $s_T=-1/T\to0$，极限线为 $(u,0)$。测地流的横截演化是 $(u,w)\mapsto(u+tw,w)$，这条极限线上的范数保持不变，不是指数收缩线。实际上任意非零横截数据要么范数恒定不为零，要么出现线性增长，因此没有负曲率 Anosov 分裂中的收缩方向。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**解 33.5。** 由 (33.6)，一周期的稳定法向幅度为
$$
j_-(L)=\exp\left(\int_0^L s_-(\phi_t(x,v))\,dt\right),
$$
在闭定向曲面上，平行法向也随周期速度回到原向量，故这就是稳定乘子。由于 $-b\le s_-\le-a$，乘子位于所述闭区间。两条特征线的生成向量可取 $(u,s_-u)$ 和 $(u,s_+u)$（$u$ 为单位法向），其 Wronskian 配对为 $s_+-s_-\ge2a>0$且被 $d\phi_L$ 保持，故两个乘子之积为一，不稳定乘子为其倒数。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**解 34.1。** 外半径 $R+\varepsilon$、内半径 $R-\varepsilon$，直接相减得
$$
\frac{4\pi}{3}\bigl[(R+\varepsilon)^3-(R-\varepsilon)^3\bigr]
=8\pi R^2\varepsilon+\frac{8\pi}{3}\varepsilon^3.
$$
原面积为 $4\pi R^2$、$\chi=2$，代入 (34.3) 给同一个值。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**解 34.2。** 在圆柱侧面上，取偏移参数 $|t|<R$ 且仅在远离端部的局部侧面讨论。圆周方向上 $D\nu$ 的特征值为 $1/R$，母线方向的法向不变，所以两条主曲率是 $-1/R,0$。由 (34.1) 变为 $-1/(R+t),0$，面积因子 $(1+t/R)\cdot1$，直接比相同轴高与相同角宽截出的圆柱面积也可核查。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**解 34.3。** 两球面间距最小的两点为 $\delta e_1,-\delta e_1$，其外法向均指向间隙，并在法向距离 $\delta$ 处到达原点。任取分属两球面的点，其距离至少为 $2\delta$，故两法向段的长度均小于 $\delta$ 时不可能相交。各球面的外法向因子均为 $1+t$，在 $t=\delta$ 处非零；焦点发生在向内距离一处。故这是全局法向相交，而非局部微分退化。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**解 34.4。** 亏格二给 $\chi=-2$，所以管体积为 $2\varepsilon A-8\pi\varepsilon^3/3$。两侧面积因子分别为 $1\mp\varepsilon\tau+\varepsilon^2K$，相加为 $2+2\varepsilon^2K$。积分并用 $\int_\Sigma K=-4\pi$，面积和为 $2A-8\pi\varepsilon^2$。这个值同时等于管体积关于 $\varepsilon$ 的导数。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**解 34.5。** 正侧减负侧时常量项和 $t^2K$ 项相消，只剩 $-\varepsilon^2\int_\Sigma\tau\,dA$。外定向球面 $\tau=-2/R$，因此差为 $8\pi R\varepsilon^2>0$；直接从球壳公式算 $(4\pi/3)[(R+\varepsilon)^3+(R-\varepsilon)^3-2R^3]$ 也给一样的正值。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**解 35.1。** 第一法基指向圆心，第二根可取垂直圆平面，于是 $\kappa_1=1/R,\kappa_2=0$，从而 $J=1-z_1/R$ 正。圆长 $\ell=2\pi R$，所以管体积为 $2\pi^2 R\varepsilon^2$，侧面积为 $4\pi^2 R\varepsilon$。半径 $\varepsilon<R$ 时，利用参数式 $((R-z_1)\cos\theta,(R-z_1)\sin\theta,z_2)$，由于 $R-z_1>0$，由绕轴角（模 $2\pi$）、离轴距离及第三坐标可唯一恢复 $\theta,z_1,z_2$，故整个法向圆盘映射单射。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**解 35.2。** 换基可写成 $N'=NQ(s)$，其中 $Q(s)$ 是二维旋转矩阵。微分时多出的 $N Q'(s)z$ 位于法空间，计算体积行列式时被全部法列吸收；具体地，旧基矩阵为 $N$，新基为 $\widetilde N=NQ$，同一法向向量的坐标满足 $z_{\mathrm{old}}=Qz_{\mathrm{new}}$，曲率向量的坐标亦满足 $\kappa_{\mathrm{new}}=Q^T\kappa_{\mathrm{old}}$，故内积保持。因而同一个点的因子仍为 $1-\kappa\cdot z$。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**解 35.3。** 纤维总权重为 $\omega_k\varepsilon^k$，其第一矩为 $\omega_k\varepsilon^k\gamma(s)-\omega_k\varepsilon^{k+2}\kappa(s)/(k+2)$。相除得偏移为 $-\varepsilon^2\kappa(s)/(k+2)$。圆曲线的曲率向量指向圆心，故偏移方向朝外；沿整圆积分后各偏移相消，管的整体重心仍位于圆心。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**解 35.4。** 垂直投影参数在两端之间时，邻域是直径 $2\varepsilon$ 的法圆盘沿长度 $\ell$ 的圆柱。投影落在段外时，最近点改为相应端点，两外侧给两个半径 $\varepsilon$ 的半球。因此总体积为 $\omega_{n-1}\varepsilon^{n-1}\ell+\omega_n\varepsilon^n$。闭曲线没有端点区，(35.2) 中只会有第一项。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**解 35.5。** 固定 $\varepsilon$ 后，法空间的极坐标切列长因子给 $\varepsilon^{k-1}dA_{\eta}$。$\partial_s E$ 的法向部分是法基的无穷小正交转动作用在 $\varepsilon\eta$ 上，因此垂直于 $\eta$，已落在这组法球切列的张成空间中。减去这部分后只剩 $T$ 的系数 $1-\varepsilon\sum_i\kappa_i\eta_i$。在法球上对称性给线性项积分为零，而单位法球面积为 $k\omega_k$（由极坐标积分，单位球体积等于其面积乘 $\int_0^1 r^{k-1}dr=1/k$），从而积分得到 $k\omega_k\ell\varepsilon^{k-1}$。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**解 36.1。** $s_{-1}=\sinh t$、$k_{-1}=\cosh t$，$\kappa=0$ 时 $h=\cosh t$，$\kappa(t)=-\tanh t$，其导数 $-\operatorname{sech}^2t=-1+\tanh^2t$，符合 (36.4)。若 $\kappa=1$，$h=\cosh t-\sinh t=e^{-t}$，$\kappa(t)=1$ 恒定，满足 $0=-1+1$。两种情形的 $h$ 都不为零，但第一种横向膨胀，第二种沿正向指数收缩；都只说明局部微分演化。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**解 36.2。** 此时 $h(t)=\cos t-\sin t$，最小正根为 $\pi/4$。在此前该主方向的微分未退化，但其他主方向可能先出现焦点，不同初始点的法向测地线也可能提前相交，并出现全局距离割点。因此不能断言全曲面的正则法向管半径等于 $\pi/4$；任何含该点的更大开参数区间都不可能给出法向微分同胚，故 $\pi/4$ 只是此正则法向管半径的上界。此处论证针对正则管状坐标，而非仅凭单射性排除某一点的微分奇性。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**解 36.3。** 从正常极坐标，体积为 $4\pi\int_{R-\varepsilon}^{R+\varepsilon}\sinh^2u\,du$，其中原函数为 $\sinh(2u)/4-u/2$。所以

$$
V=2\pi\cosh(2R)\sinh(2\varepsilon)-4\pi\varepsilon.
$$

用 (36.5)，$A=4\pi\sinh^2 R,\chi=2$，得到 $8\pi\sinh^2R\sinh\varepsilon\cosh\varepsilon+2\pi\sinh(2\varepsilon)-4\pi\varepsilon$。借 $\cosh(2R)=1+2\sinh^2R$，恰等于上述直接结果。在单连通完备双曲空间中，从球心出发的极坐标在正半径全域单射（Cartan–Hadamard 定理）；$\varepsilon<R$ 保证内半径仍为正，故球面法向坐标确无交叠。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**解 36.4。** 记 $a(x)=2\sin x\cos x$、$b(x)=4\pi\int_0^x\sin^2t\,dt=2\pi(x-\sin x\cos x)$。由 (36.5)，两次测量 $V_i=a(\varepsilon_i)A+b(\varepsilon_i)\chi$。在指定区间 $a>0$，比值为

$$
\frac{b(x)}{a(x)}=\pi\left(\frac{x}{\sin x\cos x}-1\right).
$$

设 $y=2x\in(0,\pi)$，则 $x/(\sin x\cos x)=y/\sin y$，导数的分子 $\sin y-y\cos y$ 从零出发，其导数为 $y\sin y>0$，故比值严格递增。因此 $\Delta=a_1b_2-a_2b_1>0$。解线性方程得 $A=(V_1b_2-V_2b_1)/\Delta$、$\chi=(a_1V_2-a_2V_1)/\Delta$。实际两次半径都须在真正的法向单射区间内。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**解 36.5。** Jacobian 只有一次混合项 $-(\kappa_1+\kappa_2)k_cs_c$ 为奇函数，故正负两侧的体积差为

$$
-2\left(\int_0^\varepsilon k_c(t)s_c(t)\,dt\right)
\int_\Sigma(\kappa_1+\kappa_2)\,dA
=-s_c(\varepsilon)^2\int_\Sigma(\kappa_1+\kappa_2)\,dA.
$$

反转法向时 $\kappa_i$ 变号，两侧也互换，公式符号正好反转。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**解 37.1。** 此时 $m=1,k=3$，$\omega_3=4\pi/3$，故在本章给定光滑紧嵌入闭曲线的法向单射半径内，精确管体积为 $4\pi\varepsilon^3\ell/3$。由于切空间为一维，$J=1-\operatorname{tr}S_z$；形算子关于 $z$ 线性，第二项在中心对称的三维法球上积分为零。故管体积仅为法球体积与弧长之积。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**解 37.2。** 各因子外径向法向的形算子在其切向一维块分别为 $-1/R_1$、$-1/R_2$，在另一块为零。因此 $J=(1+z_1/R_1)(1+z_2/R_2)$。除常数外的每一项含某个坐标的一次奇幂，在圆盘上的积分为零。于是 $\operatorname{Vol}(\operatorname{Tube}_\varepsilon N)=4\pi^3 R_1R_2\,\varepsilon^2$，对 $0<\varepsilon<\min(R_1,R_2)$ 可用：与 37.4 节同理，各环境平面分量均不为零，使两径向最近点及法向坐标唯一。环面为内在平坦，$\chi=0$，且面积为 $4\pi^2 R_1R_2$，与 (37.4) 精确相同。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**解 37.3。** 本征维数二、余维三，面积 $A=4\pi R^2$，$\chi=2$。代 (37.4) 得

$$
V=\frac{16\pi^2R^2}{3}\varepsilon^3+
\frac{16\pi^2}{15}\varepsilon^5.
$$

法方向一为球面外法向，另两方向在整个三维子空间的正交补内，形算子为零。因此 $J=(1+z_1/R)^2$，在三维球上积分为 $4\pi\varepsilon^3/3+4\pi\varepsilon^5/(15R^2)$，乘原球面积得同式。若将环境点写成 $(x,w)\in\mathbb R^3\times\mathbb R^2$，其至二球面的距离平方为 $(|x|-R)^2+|w|^2$。当 $\varepsilon<R$ 时，管内点必有 $x\ne0$，其唯一最近点为 $(Rx/|x|,0)$，故指定范围内确可使用该法圆盘公式。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**解 37.4。** 原来的子流形的三维体积为 $A_3=8\pi^2R^2r$。在法圆盘中 $J=(1+z_1/R)^2(1+z_2/r)$；含 $z_2$ 的所有项都为奇函数，$z_1$ 的一次项也积分为零。剩下 $\pi\varepsilon^2+\pi\varepsilon^4/(4R^2)$，故精确管体积为

$$
V=8\pi^3R^2r\,\varepsilon^2+2\pi^3 r\,\varepsilon^4.
$$

圆周因子的本征维数为一，标量曲率为零；乘积度量的标量曲率仅由二球面贡献（$2/R^2$），故不存在 $r^{-2}$ 曲率修正项。允许的半径可取 $0<\varepsilon<\min(R,r)$；再次由分因子径向距离平方求和，知两个最近点均唯一。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**解 37.5。** 两半径相同时 $A_4=16\pi^2R^4$，所以 37.4 的明式化为

$$
V=16\pi^3R^4\varepsilon^2+8\pi^3R^2\varepsilon^4
+\frac23\pi^3\varepsilon^6.
$$

整体缩放时，半径 $R\mapsto\lambda R$，且管厚 $\varepsilon\mapsto\lambda\varepsilon$，故三项分别乘以 $\lambda^{4+2}$、$\lambda^{2+4}$ 与 $\lambda^6$，均满足环境六维体积的缩放律。若只缩放 $R$ 而保持管厚不变，则比较的是不同相对厚度的管状邻域，三项不必具有相同的缩放倍数。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**解 38.1。** 由 Codazzi，两项 $(\mu I-S)\nabla_XY$ 和 $(\lambda I-S)\nabla_YX$ 相等；消去特征值方向导数正是使用常特征值假设的地方。两项分别在 $E_\lambda,E_\mu$ 内，故同为零；第二项为零即 $\nabla_YX\in E_\lambda$。又对任意 $Y\in E_\mu$，度量相容性给 $\langle\nabla_XX',Y\rangle=-\langle X',\nabla_XY\rangle=0$，故 $\nabla_XX'$ 无 $E_\mu$ 分量。因此 $E_\lambda$ 对两个分布方向的协变导数都保持不变。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**解 38.2。** 非零主曲率为三、重数一，由第 38.2 节得局部模型 $S^1(1/3)\times\mathbb R^2\subset\mathbb R^4$。中心映射为 $C=x+\nu/3$，在非零主方向上的导数为零，在零主方向构成的固定二维空间 $W$ 上导数为恒等；其在 $W^\perp$ 上的投影为固定中心。由于 $\nu$ 垂直于 $W$，有 $x_{W^\perp}-C_{W^\perp}=-\nu/3$，故浸入在二维正交补中的投影到中心的距离为 $1/3$，即该广义圆柱的半径。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**解 38.3。** 单位球面中 $\lambda\mu=-1$，故 $\mu=-1/2$。两半径由 (38.3) 后的公式分别为 $r=1/\sqrt{1+4}=1/\sqrt5$、$s=1/\sqrt{1+1/4}=2/\sqrt5$。前者的球维数二、后者维数三，局部模型是 $S^2(1/\sqrt5)\times S^3(2/\sqrt5)\subset S^6$。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**解 38.4。** 第一主曲率为 $-s/r=-4/3$，重数一；第二为 $r/s=3/4$，重数二。混合主平面曲率由 Gauss 为 $1+(-4/3)(3/4)=0$。第二因子内的任一二维主平面曲率为 $1+(3/4)^2=25/16$，也恰等于半径 $s=4/5$ 的球面的 $s^{-2}$。第一因子只有一维，不能在其中选二维截面。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**解 38.5。** 由 (38.2) 两主曲率的乘积为四，故另一主曲率为四。二者同号，与单位球面中乘积为负一的情形不同。球面分类还使用 $x$ 为环境中的 Euclidean 单位向量及相应的环境 Gauss 公式，从而构造固定的正交球面因子。上述数值关系仅给出必要条件，不能据此将球面乘积的局部分类推广到负曲率环境。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**解 39.1。** 第一个正焦参数为 $t=\alpha=\pi/6$，第二因子塌缩，焦集维数为 $p=1$。负方向最近焦参数为 $t=\alpha-\pi/2=-\pi/3$，第一因子塌缩，焦集维数为 $q=3$。极小要求 $\tan^2\alpha=q/p=3$，但 $\tan^2(\pi/6)=1/3$，故初始乘积尚非极小。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**解 39.2。** $n=5$，(39.2) 给 $r=\sqrt{2/5}$、$s=\sqrt{3/5}$。选 $\nu=(su,-rv)$，两主曲率依次为 $-\sqrt{3/2}$（重数二）与 $\sqrt{2/3}$（重数三）；其平方和为 $2(3/2)+3(2/3)=5$。依 (39.3) 或在 (39.4) 中取 $f=1$，二阶面积变分除以原面积为 $-2n=-10$。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**解 39.3。** 由 $n=5,p=2,q=3$，一阶单因子谱均为五，因此 $\Lambda_{1,0}=\Lambda_{0,1}=5$，$\Lambda_{1,1}=10$。二阶单因子谱为 $\Lambda_{2,0}=(5/2)\cdot2\cdot3=15$，$\Lambda_{0,2}=(5/3)\cdot2\cdot4=40/3$，均大于 $2n=10$。负空间维数为一加两个一阶空间维数，即 $1+3+4=8$；核为一阶与一阶的张量积，维数 $3\cdot4=12$。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**解 39.4。** 第一因子的坐标函数的本征值为 $n$，故分部积分得 $\int |\nabla f|^2=n\int f^2$。将 $|S|^2+n=2n$ 代入 (39.4)，得 $Q(f)=-n\int f^2<0$（$f$ 非零）。若 $f=u_1v_1$，则两个一阶本征值之和为 $2n$，故 $Q(f)=0$，且 $(\Delta+2n)f=0$，因而该函数确为 Jacobi 算子的非零核元素。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**解 39.5。** 跨因子无穷小旋转由反对称块矩阵 $\begin{pmatrix}0&B\\-B^{\mathsf T}&0\end{pmatrix}$ 给出，其中 $B$ 可任取 $(p+1)\times(q+1)$ 实矩阵。作用在 $(ru,sv)$ 得速度 $(sBv,-rB^{\mathsf T}u)$，其法向分量为 $(s^2+r^2)u^{\mathsf T}Bv=u^{\mathsf T}Bv$。各坐标乘积线性独立（若 $\sum B_{ij}u_iv_j$ 恒为零，分别取两球面上的标准基向量即知每个 $B_{ij}=0$），且按乘积谱公式张成 $(1,1)$ 的完整本征空间，所以核维数即 $(p+1)(q+1)$。反之单个环境子空间内部的反对称转动给速度如 $(rCu,0)$，与 $\nu$ 内积为 $rs\langle Cu,u\rangle=0$；它只有切向分量，因此不产生非零法向 Jacobi 函数。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**解 40.1。** 当 $S=0,h=0$ 时，扩张联络为 Euclidean 平直切丛联络与平凡线丛普通微分的直和。用标准坐标标架及固定单位末列给出平行平凡化，$\vartheta(X)=(X,0)$，积分得 $F(x)=(x,0)$（可加任意平移）。单位法向为最后一个标准基向量，其导数为零，故形算子为零。其他任一平行等距平凡化仅相差固定正交矩阵，原函数仅相差常向量，因而带指定法向的实现相差刚性运动。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**解 40.2。** 平直度量下曲率零，而 $\det S=0$，满足二维 Gauss；常 $S$ 使 Codazzi 自动成立。取 $F(u,v)=(R\cos(u/R),R\sin(u/R),v)$，两坐标导数互相正交且单位长，故拉回度量为 $du^2+dv^2$。取外向法向 $\nu=(\cos(u/R),\sin(u/R),0)$，则 $\nu_u=F_u/R,\nu_v=0$，按 $S=-D\nu$ 得 $S=\operatorname{diag}(-1/R,0)$。这里 $F$ 不是全局单射，因为 $F(u+2\pi R,v)=F(u,v)$，但确为全域光滑等距浸入。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**解 40.3。** 直接代入得 $D_X\zeta_0=(kX,0,0)$、$D_X\nu_0=(-SX,0,0)$。再对第一个求曲率，切向为 $k(\nabla_XY-\nabla_YX-[X,Y])=0$，法向为 $k(h(X,Y)-h(Y,X))=0$，位置方向为 $-\epsilon k^2(\langle X,Y\rangle-\langle Y,X\rangle)=0$。它们分别由无挠性和两个双线性型的对称性保证，不要求 Gauss 方程先成立。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**解 40.4。** $h(X,Y)=\lambda\langle X,Y\rangle$，代入 Gauss 得 $R^M(X,Y)Z=(c+\lambda^2)(\langle Y,Z\rangle X-\langle X,Z\rangle Y)$，任一截面曲率皆为 $c+\lambda^2$。$\lambda$ 常数时 Codazzi 成立，但若给定底空间的截面曲率与该数值不同，即违反 Gauss 必要条件，所以不可能有相应浸入。基本定理的存在性只针对满足兼容条件的数据。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**解 40.5。** 万有覆盖 $\mathbb R^2$ 上的联络平凡，平行标架为 $(\partial_u,\partial_v,\nu_0)$，环境一形式为 $\vartheta=(du,dv,0)$，原函数为 $F(u,v)=(u,v,0)+\text{常量}$。假设圆柱长度参数 $L>0$；盖变换 $u\mapsto u+L$ 保持联络与标架，故 holonomy 为恒等。然而 $\int_{u\text{圆周}}\vartheta=(L,0,0)\ne0$，原函数并不具有相应周期性，因而不能下降。改变平行平凡化仅将该非零周期作用以正交矩阵，无法使其为零。这是欧氏浸入基本定理中的独立平移周期障碍。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**解 41.1。** 取 $X=e_1,Y=e_2,Z=e_2,W=e_1$，Gauss 给 $K_M=\langle B(e_1,e_1),B(e_2,e_2)\rangle-\|B(e_1,e_2)\|^2$。把各法分量按正交基展开，令 $h^\alpha_{ij}=\langle B(e_i,e_j),\xi_\alpha\rangle=\langle A_{\xi_\alpha}e_i,e_j\rangle$。于是 $K_M=\sum_\alpha(h^\alpha_{11}h^\alpha_{22}-(h^\alpha_{12})^2)=\sum_\alpha\det A_{\xi_\alpha}$。法基任选，不影响该求和。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**解 41.2。** 两形算子的行列式分别为 $-1,1$，Gauss 方程右侧为零，与平直度量的 $K_M$ 一致。由于形算子与两联络在标准标架中皆为常数据，Codazzi 方程亦成立。然而 $A_1A_2-A_2A_1=\begin{pmatrix}0&2\\-2&0\end{pmatrix}$，作用于 $e_1$ 得 $(0,-2)$，故 $\langle[A_1,A_2]e_1,e_2\rangle=-2$。而左侧 $\langle R^\perp(e_1,e_2)\xi_1,\xi_2\rangle=0$，违反 Ricci 必要条件，不存在具有给定法丛联络及第二基本形式的等距浸入。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**解 41.3。** 两个矩阵行列式都零，符合 Gauss；两形算子与切、法联络在标准平行标架中均为常数据，所以 Codazzi 成立，且对角矩阵交换，符合平直法联络的 Ricci 方程。取

$$
F(u,v)=(R\cos(u/R),R\sin(u/R),s\cos(v/s),s\sin(v/s)).
$$

两切坐标导数位于两个正交平面内且单位长，第一基本形式欧氏。单位法向 $\nu_1=(\cos(u/R),\sin(u/R),0,0)$、$\nu_2=(0,0,\cos(v/s),\sin(v/s))$ 正交。导数 $\partial_u\nu_1=F_u/R,\partial_v\nu_1=0$，$\partial_u\nu_2=0,\partial_v\nu_2=F_v/s$，各导数纯切向，所以法联络平直，且形算子为所给两个负号对角矩阵。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**解 41.4。** 计算 $JS=\begin{pmatrix}-b&a\\a&b\end{pmatrix}$。令 $a'=a\cos\theta-b\sin\theta,b'=b\cos\theta+a\sin\theta$，则 $S_\theta=\begin{pmatrix}a'&b'\\b'&-a'\end{pmatrix}$，对称且无迹。行列式 $-(a'^2+b'^2)=-(a^2+b^2)$，因为 $(a',b')$ 是 $(a,b)$ 的平面旋转。因此 Gauss 曲率值保持。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**解 41.5。** 直接微分得 $F_u=(-\cosh v\sin u,\cosh v\cos u,0)$、$F_v=(\sinh v\cos u,\sinh v\sin u,1)$，而 $G_u=F_v,G_v=-F_u$。因此两者同有度量 $\cosh^2 v(du^2+dv^2)$，且 $G_u\times G_v=F_u\times F_v$，共同的定向单位法向为 $\nu=(\cos u/\cosh v,\sin u/\cosh v,-\tanh v)$。对二阶导数与 $\nu$ 配对，$F$ 的第二基本形式矩阵为 $\begin{pmatrix}-1&0\\0&1\end{pmatrix}$；$G$ 的由 $G_{uu}=F_{vu},G_{uv}=F_{vv},G_{vv}=-F_{uv}$ 得 $\begin{pmatrix}0&1\\1&0\end{pmatrix}$。除以共同的度量因子 $\cosh^2v$ 即两形算子。在由 $(u,v)$ 正向归一化的切基中，$J$ 正是练习 41.4 的矩阵，因此 $S_G=-JS_F$，即伴随族角 $\theta=-\pi/2$。两者皆无迹，均为最小浸入；该计算实际得到一组等距但外在形算子不同的曲面。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**42.1 解。** $f'=f''=0$，故 $\nabla_TT=\nabla_TX=\nabla_XT=0$，$\nabla_XY=\nabla_X^hY$。径向截面曲率为 $0$，切片截面曲率为 $K_h/a^2$。这就是区间与常数缩放切片 $(N,a^2h)$ 的普通黎曼直积；常数缩放不改联络而使截面曲率反比缩放。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**42.2 解。** $f'=f''=e^r=f$，且切片曲率为零。因此由 (42.4) 径向曲率为 $-1$；若切片维数 $m\ge2$，切片平面曲率为 $-(f')^2/f^2=-1$。由 (42.3) 混合项和完整曲率张量均等于常曲率 $-1$ 的对应项，故所有二维截面都是 $-1$；在 $m=1$ 时仅有径向二维截面，结论同样成立。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**42.3 解。** $f'=\cos(r/2)$，$f''=-\frac12\sin(r/2)=-f/4$。所以径向曲率 $1/4$；当 $m\ge2$ 时切片曲率为 $(1-\cos^2(r/2))/(4\sin^2(r/2))=1/4$。由完整曲率公式知任意截面曲率为 $1/4$（$m=1$ 时仍成立，切片平面不存在）。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**42.4 解。** 由 $(r')^2=1-\ell^2/r^2\ge0$，在 $r>0$ 有 $r\ge\ell$。若某点 $r=\ell$，则 $r'=0$。由 $r''=ff'|\dot y|_h^2=r|\dot y|_h^2$，以及 $|\dot y|_h=\ell/r^2$，得到 $r''=\ell^2/r^3=1/\ell>0$。所以该点确是严格局部径向最低点而非沿径向的最大点。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**42.5 解。** 沿径向测地线，$h(X,X)$ 恒定。令 $a=|X|_h>0$，则 $|J|_g=af(r)$。其关于径坐标的一阶及二阶导数分别为 $af'$ 与 $af''$。由 (42.4)，$K_g(T,J)=-f''/f=-\frac{d^2|J|_g/dr^2}{|J|_g}$。该结论针对所给径向测地变分的特定横向 Jacobi 场，并非任意 Jacobi 场范数均满足的公式。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**43.1 解。** 在 $f(r)>0$ 的任一连通区间内使用该翘曲度量。$k=1$，取 $C=1$，有 $f''+f=0$ 和 $(f')^2+f^2=1$。由 (43.2) $\lambda=m$，空间维数为 $m+1$，故 $\operatorname{Scal}_g=m(m+1)$。这与全部截面曲率为一也是一致的。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**43.2 解。** 平坦切片满足 $k=0$，且 $f''=a^2f$。取 $C=-a^2$，有 $f''+Cf=0$ 及 $(f')^2+Cf^2=0$，故由 Einstein 方程得 $\lambda=-ma^2$。由于切片具有常截面曲率 $k$（为零），由完整曲率张量公式知翘曲积的所有截面曲率均为 $-a^2$。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**43.3 解。** 取切片中来自第一球面因子的一条 $g$ 单位方向。它与径向形成的平面曲率为零；与同一球面因子的另一单位方向形成的平面曲率为 $2/r^2$；与另一因子的两个单位方向形成的平面各为 $-1/r^2$。Ricci 和为 $0+2/r^2-1/r^2-1/r^2=0$。对另一球面因子的单位基方向同理，径向 Ricci 亦为零。为核对完整张量的非对角分量，(43.1) 给径切混合项为零；切片项为 $\operatorname{Ric}_h-3h=0$，这里用到两球面 Ricci 张量的直和公式。因此完整 Ricci 张量为零，而上述非零截面曲率说明不平坦。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**43.4 解。** 体积由 (43.4) 为 $|N|_h(b^{m+1}-a^{m+1})/(m+1)$。径向调和一般式为 $u(r)=A+B r^{1-m}$，两个边界值给

$$
 u(r)=\frac{r^{1-m}-a^{1-m}}{b^{1-m}-a^{1-m}}.
$$

因为 $0<a<b$ 且 $m\ge2$，分母非零。该函数满足两个给定的边界值，且 $r^m u'$ 为常数，因而满足径向调和方程。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**43.5 解。** 此处 $C=\lambda/m=-1$。$f''=f$ 且 $(f')^2-f^2=\sinh^2r-\cosh^2r=-1=k$，故 Einstein 方程满足。径向截面为 $-1$，切片平面曲率为 $-1+(K_h+1)/\cosh^2r$。对径向函数 $u$，由 (43.5) 得 $\Delta_gu=u''+m\tanh r\,u'$；一般函数再加 $\cosh^{-2}r\,\Delta_hu$ 项。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

**44.1 解。** $\nabla u=\lambda x$，故时间依赖流满足 $\partial_t\phi_t=\frac{\lambda}{1-2\lambda t}\phi_t$，从初值 $\phi_0(x)=x$ 得 $\phi_t(x)=(1-2\lambda t)^{-1/2}x$。当 $1-2\lambda t>0$，拉回 Euclidean 度量乘因子 $(1-2\lambda t)^{-1}$，再乘 (44.2) 的时间因子便恰为原度量，符合 Ricci 恒零且原流不变。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

**44.2 解。** 由 (44.3) 得 $\Delta u=n\lambda-R$，由 (44.4) 得 $|\nabla u|^2=C-R+2\lambda u$。因此 $\Delta_u u=\Delta u-|\nabla u|^2=n\lambda-C-2\lambda u$。当 $\lambda\ne0$ 时，若替换 $u$ 为 $u+d$（$d$ 常数），则 $C$ 替换为 $C-2\lambda d$，故右侧组合不变；左侧漂移算子与函数导数也不变。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

**44.3 解。** 孤子方程给 $\nabla^2u=(\lambda-\mu)g$，取迹 $\Delta u=n(\lambda-\mu)$。闭流形上 Laplace 积分为零，所以 $n(\lambda-\mu)\operatorname{Vol}(M)=0$，即 $\lambda=\mu$。再得 $\Delta u=0$，乘 $u$ 分部积分给梯度范数平方积分零，连通性说明 $u$ 常值。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

**44.4 解。** 直积的径向 Ricci 为零，球方向 Ricci 为 $(m-1)/a^2$ 倍度量。势的径向 Hessian 为 $b$，球方向 Hessian 为零。因此两个方向都满足同一 $\lambda$ 恰当 $b=\lambda=(m-1)/a^2$（收缩型）。标量曲率 $R=m(m-1)/a^2=m\lambda$，$|\nabla u|^2=b^2r^2$，$2\lambda u=\lambda b r^2$，两后项相消，故常数 $C=m\lambda$。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

**44.5 解。** (44.8) 给 $(e^{-u}f^m w')'=0$，故通解为

$$
w(r)=A+B\int_{r_0}^r e^{u(s)}f(s)^{-m}\,ds .
$$

普通径向调和函数的积分式中不含 $e^u$ 因子（见第 43 章），因为普通算子使用体积密度 $f^m$，而漂移算子使用加权密度 $e^{-u}f^m$。若 $u$ 为常数，其差异可吸收到积分常数 $B$ 中。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

**45.1 解。** 两式相减 $u''-u'f'/f=0$，故 $(u'/f)'=(u''f-u'f')/f^2=0$；因极点外 $f>0$，积分为 $u'=Cf$。代回 $-f''/f+Cf'=0$ 得 $(f'-Cf^2/2)'=0$，利用极点初值 $f(0)=0,f'(0)=1$ 得 $f'=1+Cf^2/2$。全过程没有除以 $f'$，故在可能的驻点也合法。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

**45.2 解。** 由 (45.7)，$K(0)=2a^2=8$，守恒常数 $R+|\nabla u|^2=4a^2=16$。尺度函数趋于 $1/a=1/2$，故远端圆周长度趋于 $2\pi/a=\pi$。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

**45.3 解。** 写 $g=F(dx^2+dy^2)$，$F=(1+a^2r^2)^{-1}$，二维曲率 $K=-(2F)^{-1}\Delta_{\mathrm E}\log F$（采用欧氏 $\operatorname{div}\nabla$ 的符号）。对 $\log F=-\log(1+a^2r^2)$ 求径向导数并加上 $r^{-1}\partial_r$，得 $\Delta_{\mathrm E}\log F=-4a^2/(1+a^2r^2)^2$（在 $r=0$ 处由光滑性取极限），故 $K=2a^2/(1+a^2r^2)$。因为 $1+a^2r^2=\cosh^2(a\rho)$，恰与 (45.7) 相同。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

**45.4 解。** 当 $L\to\infty$ 时，$\log\cosh(aL)=aL-\log2+o(1)$，故通常球面积 $V(L)\sim(2\pi/a)L$，而加权面积 $\pi\sinh^2(aL)/a^2\sim\pi e^{2aL}/(4a^2)$。闭流形的加权积分可对常值测试函数应用散度定理而不产生边界项。在雪茄孤子的非紧情形，须另行控制无穷远处的积分、边界或截断项，不能直接令 $\int\Delta_u R\,e^{-u}$ 为零。事实上取 $u_0=0$，在半径 $L$ 的球上由加权散度定理有
$$
\int_{\rho<L}\Delta_uR\,e^{-u}dV_g
=2\pi e^{-u(L)}f(L)R'(L)=-16\pi a^2\tanh^2(aL),
$$
其中 $R=4a^2\operatorname{sech}^2(a\rho)$，$R'=-8a^3\operatorname{sech}^2(a\rho)\tanh(a\rho)$。当 $L\to\infty$，该通量趋于非零值 $-16\pi a^2$，明确显示未消失的边界项。因此该模型不与闭流形的稳态刚性结论矛盾。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

**45.5 解。** $C>0$ 时令 $a=\sqrt{C/2}$，尺度函数为 $\tan(a\rho)/a$，其导数为 $\sec^2(a\rho)$，二阶导数为 $2a\sec^2(a\rho)\tan(a\rho)$。所以 $K=-f''/f=-2a^2\sec^2(a\rho)$，在有限距离 $\rho=\pi/(2a)$ 处趋负无穷。此外圆周长度 $2\pi f$ 此时发散，而光滑第二极点必须让圆周长度随径向距离趋零且曲率保持有限；故不能将该终端作为光滑极点补入。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

**46.1 解。** $\operatorname{tr}h=2an$，保持测度要求 $\phi=an$。由 (46.6)，$\mathcal F'=-2a\int(R+\Delta f)dm=-2a\mathcal F$，最后使用 $\int\Delta f\,dm=\int|\nabla f|^2dm$。直接取 $g_s=e^{2as}g$、$f_s=f+nas$，体积乘 $e^{nas}$、权重乘 $e^{-nas}$，故测度确实固定，曲率和梯度范数平方均乘 $e^{-2as}$，所以 $\mathcal F_s=e^{-2as}\mathcal F$，导数一致。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

**46.2 解。** $h=0$ 且由 (46.2) 得一阶质量约束 $\int\phi\,dm=0$。式 (46.5) 为

$$
 \mathcal F'=-\int_M (R+2\Delta f-|\nabla f|^2)\phi\,dm .
$$

令 $\phi$ 为括号内函数减去其加权均值，该测试满足一阶质量约束，例如取 $f_s=f+s\phi+\log\int_M e^{-(f+s\phi)}dV_g$，则实际质量恒一，且附加常数在 $s=0$ 的导数为 $-\int\phi\,dm=0$。驻值条件迫使该函数的加权方差为零，故其在 $M$ 上为常数。由 $\int\Delta f\,dm=\int|\nabla f|^2dm$ 及总质量为一，积分得到该常数为 $\mathcal F(g,f)$。因此一阶驻值的必要方程为 $R+2\Delta f-|\nabla f|^2=\mathcal F(g,f)$，反之该方程也保证在上述约束变化下的一阶驻值。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

**46.3 解。** 空间常值的归一要求 $u\operatorname{Vol}(M)=1$，即 $u=1/V(t)$。因 $R$ 空间常数，体积变分 $V'=-\int R\,dV_g=-RV$，故 $u'=-V'/V^2=Ru$。又 $\Delta u=0$，恰满足 (46.7)。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

**46.4 解。** 从 $\kappa=1,n=2$ 得 $g(t)=(1-2t)g_0$（$t<1/2$），标量曲率为 $2/(1-2t)$。Rayleigh 公式中此项为空间常数，梯度积分的最小值零由常函数取得；故 $\lambda_{\mathcal F}=2/(1-2t)$，导数 $4/(1-2t)^2$。平方公式中 $\operatorname{Ric}=g(t)/(1-2t)$，常密度的 Hessian 为零，故归一质量给导数 $2\cdot2/(1-2t)^2$，相符。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

**46.5 解。** 两式相减得 $\nabla^2(f_1-f_2)=0$，取迹 $\Delta(f_1-f_2)=0$。分部积分说明差函数梯度平方积分为零，连通性故差为常数 $C$。归一质量一给 $1=\int e^{-f_1}dV=e^{-C}\int e^{-f_2}dV=e^{-C}$，故 $C=0$。全过程在固定时刻的单个度量上进行，不需要任何 Ricci 流存在或唯一性结论。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

**47.1 解。** 当 $\tau$ 乘 $b$ 时，(47.1) 的预因子乘 $b^{-n/2}$。若 $f$ 增加 $C$，权重乘 $e^{-C}$，两项之积要为一恰要求 $C=-(n/2)\log b$。这是固定度量变化的结果；同时将度量乘 $b$ 时体积也会乘 $b^{n/2}$，故此时不需要对 $f$ 加任何常数。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

**47.2 解。** $R=0$，常值 $f=\log V-\frac n2\log(4\pi\tau)$，Hessian 和梯度均零。因此 $\mathcal W=f-n$，在 $\tau'=-1$ 下导数 $n/(2\tau)$。式 (47.7) 内张量等于 $-g/(2\tau)$，范数平方 $n/(4\tau^2)$，归一积分后乘 $2\tau$ 正好给上述值。平直稳态模型对于 $\mathcal F$ 取等而对于有限正尺度的 $\mathcal W$ 严格单调。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

**47.3 解。** 这里 $c=1-2t=2\tau$，初始体积 $V_0=4\pi$，故 $V=4\pi c=8\pi\tau$、$f=\log2$。$R=2/c=1/\tau$，梯度项零。所以 $\mathcal W=1+\log2-2=\log2-1$，在整个区间恒定。Ricci 为 $g/(2\tau)$，确实满足收缩孤子等号方程。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

**47.4 解。** 任意对称张量 $B$ 的特征值给 $|B|^2\ge(\operatorname{tr}B)^2/n$，等号当且仅当它是度量的标量倍数。对 $B=A-g/(2\tau)$ 应用此式，在归一测度下再用 Cauchy–Schwarz，得

$$
 \begin{aligned}
 \mathcal W'&=2\tau\int|B|^2dm
 \ge\frac{2\tau}{n}\int(\operatorname{tr}B)^2dm\\
 &\ge\frac{2\tau}{n}\left(\int(\operatorname{tr}A-n/(2\tau))dm\right)^2
 =\frac{2\tau}{n}(E-n/(2\tau))^2.
 \end{aligned}
$$

最后使用前文的 $E=\int\operatorname{tr}A\,dm$。若 $E\ne n/(2\tau)$，上述估计给出严格正的定量下界，因而强于非减性结论。两级估计同时取等当且仅当 $B$ 逐点为度量的标量倍数且 $\operatorname{tr}B$ 为空间常数（由正密度与连续性，积分等号可推出逐点等号），合起来即 $B=cg$，其中 $c$ 为空间常数。该估计取等并不要求 $c=0$；而 $\mathcal W'=0$ 才要求该张量为零。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

**47.5 解。** 由 $f=-2\log w-\frac n2\log(4\pi\tau)$，可得

$$
 \mathcal W=\int_M\left[4\tau|\nabla w|^2+\tau Rw^2-w^2\log w^2\right]dV_g
             -\frac n2\log(4\pi\tau)-n .
$$

取测试 $\eta$ 满足 $\int w\eta=0$，这是单位平方范数的一阶约束；由于 $M$ 紧且 $w>0$，对充分小的正负参数 $s$，$w+s\eta$ 保持正；令 $w_s=(w+s\eta)/\|w+s\eta\|_{L^2}$ 即得实际归一化变分，且由 $\int w\eta=0$ 知初速度仍为 $\eta$。对积分求导并分部积分，除去因子二，得到

$$
 \int_M \bigl(-4\tau\Delta w+\tau Rw-w\log w^2-w\bigr)\eta\,dV_g=0.
$$

因为这对所有正交于 $w$ 的光滑测试成立，括号为常数倍 $w$；将 $-w$ 吸入乘子后得

$$
 -4\tau\Delta w+\tau Rw-w\log w^2=Cw.
$$

乘以 $w$ 并积分，利用单位质量及分部积分，得 $C=\mathcal W+\frac n2\log(4\pi\tau)+n$。这是严格正的光滑归一化函数的一阶驻值方程；反之该方程也蕴含一阶驻值条件，但并不保证该驻值是全局最小值，亦未证明任意给定度量必有此类驻值。

</div>

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

**48.1 解。** $e^{-f}Lu=\operatorname{div}(e^{-f}\nabla u)$，在无边界紧流形上按体积密度积分为零，再除以 $Z$。若 $Lu=0$，用 (48.2) 取 $v=u$ 得 $\int|\nabla u|^2\,d\mu=0$，由光滑性与正密度梯度恒为零，连通性给常数。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

**48.2 解。** $a^2/n+b^2/(N-n)=36/3+16/2=20$。若 $b=-4$，$(a-b)^2/N=100/5=20$，且 $a/n=2=-b/(N-n)$。若 $b=4$，左侧仍二十，右侧 $(6-4)^2/5=4/5$，严格不等。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

**48.3 解。** 无权有效维数 $n$ 下界为 $nK/(n-1)=n/r^2$。对球上的环境坐标函数 $u=x_i$，单位速度大圆的二次导数为 $-u/r^2$，任意单位切向量都可作大圆初速度，故极化得到 Hessian 为 $-ug/r^2$，取迹 $\Delta u=-nu/r^2$。非零非恒定特征函数给上界相同，故 $\lambda_1=n/r^2$。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

**48.4 解。** 有限维条件给 $\lambda_1\ge NK/(N-1)=4$，故 Poincaré 常数至多为 $1/4$；由紧致性及 $N>n$ 知该界实际为严格不等式。仅假设 $\operatorname{Ric}_f\ge3g$ 时，得 $\lambda_1\ge3$，对应 Poincaré 常数至多 $1/3$，估计较弱。有限有效维数条件不能由无穷有效维数下界自动推出，因为其中还包含 $df\otimes df$ 的减项。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

**48.5 解。** $\nabla f=Kx,\ \nabla^2 f=Kg$，原 Ricci 张量为零，故 $\operatorname{Ric}_f=Kg$。$Lx_i=\Delta x_i-Kx\cdot e_i=-Kx_i$，且 $\nabla^2 x_i=0,\Gamma(x_i)=1$，由 (48.5) 得 $\Gamma_2(x_i)=K$。Gaussian 加权空间非紧致；在归一 Gaussian 测度下，坐标函数及其梯度平方可积（尤其坐标函数属于 $L^2$），但相应函数无正最大值，且零 Hessian 与函数非常值并不矛盾，故不违反紧流形中的严格谱界。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

**49.1 解。** 由 (49.6)，$I(t)\le8e^{-4t}$，故 $I(1)\le8e^{-4}$。由 (49.3)，从时刻一至平衡的相对熵下降量为 $\int_1^\infty I(t)\,dt\le2e^{-4}$。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

**49.2 解。** 记 $m_2=\int v^2\,d\mu$，则 $\int u^2=1+\varepsilon^2m_2$，$\log u^2=2\varepsilon v-\varepsilon^2v^2+O(\varepsilon^3)$，乘 $u^2$ 后积分为 $3\varepsilon^2m_2+O(\varepsilon^3)$。再减 $(\int u^2)\log(\int u^2)=\varepsilon^2m_2+O(\varepsilon^4)$，熵为 $2\varepsilon^2m_2+O(\varepsilon^3)$。紧致光滑性保证展开一致，右侧为 $(2/K)\varepsilon^2\int|\nabla v|^2$，除以 $2\varepsilon^2$ 取极限得 Poincaré 常数 $1/K$。

令 $\varepsilon\to0$ 时取非零 $\varepsilon$ 且 $|\varepsilon|$ 足够小；紧致性保证 $1+\varepsilon v>0$，因此得 $\int v^2\,d\mu\le K^{-1}\int|\nabla v|^2\,d\mu$。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

**49.3 解。** $p(t)=1+e^{2t}$。令 $p(t)=9$ 得 $t=(\log8)/2$，此时 $\|P_t v\|_9\le\|v\|_2$；更晚 $p(t)\ge9$，因概率测度上范数单调，也有同样估计。$p_0=1$ 时初始系数 $p_0-1=0$，公式中的指数始终为一，不能据此得到指数提升；原推导选的是 $p_0>1$。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

**49.4 解。** 令 $A=\int e^{ax}\,d\mu=e^{a^2/(2K)}$，对矩母函数求导得 $\int xe^{ax}\,d\mu=(a/K)A$。因此 $\operatorname{Ent}_\mu(u^2)=a(a/K)A-A\log A=Aa^2/(2K)$；又 $u'=(a/2)u$，故 $\int|u'|^2=a^2A/4$，乘以 $2/K$ 恰等于熵，得到 Gaussian 情形的等号。各积分均有限。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

**49.5 解。** 令 $a=e^{-Kt}$，由 Gaussian 矩母函数 $P_t\rho_0(x)=\exp(aq\cdot x-|q|^2/(2K)+(1-a^2)|q|^2/(2K))=\exp(aq\cdot x-a^2|q|^2/(2K))$。归一密度的均值为 $aq/K$，故 $\mathcal E(t)=a^2|q|^2/(2K)$；梯度 $\nabla\log\rho_t=aq$ 为常向量，$I(t)=a^2|q|^2$。微分有 $\mathcal E'(t)=-a^2|q|^2=-I(t)$，且 $I(t)=e^{-2Kt}I(0)$，两式都取等。

</div>

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

**50.1 解。** 此时 $n-1=2,d=N-n=2,N-1=4$，差为 $m^2/2+q^2/2-(m-q)^2/4=(m+q)^2/4$。等号当且仅当 $q=-m$，即加权 Cauchy 不等式的两个归一分量一致。若还要求 (50.4) 中全部不等式成为等号，另须径向 Hessian 的非径向特征值全部相等且径向曲率取下界。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

**50.2 解。** $m_f=(n-1)/t,\ h=(N-1)/t$，故因 $N>n$ 比较严格。实际球体积 $\omega_n R^n$，模型 $V_{N,0}(R)=R^N/N$，体积比为 $N\omega_n R^{n-N}$，随正半径严格递减且在半径趋零时发散到正无穷。这和小球真实维数为 $n$ 一致。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

**50.3 解。** 由 (50.10)，$\mu(B(o,5))\le(5/2)^4\mu(B(o,2))\le3\cdot625/16=1875/16$。该估计仅使用半径为二时的已知体积上界，不需要与模型测度作归一化。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

**50.4 解。** 圆柱由平面沿第一坐标 $L$ 周期商去。从原点到 $(at,bt)$ 的最短长度由所有提升 $(at+kL,bt)$ 的最小范数给出。原提升在 $|at|\le L/2$ 时最短，所以若 $a\ne0$，$c(u)=L/(2|a|)$；若 $a=0$，切割时刻无穷。常权单位密度下，截断前 $J_f(t,u)=t$，截断为零在有限 $c(u)$ 处给一项 $-c(u)\delta_{c(u)}$ 的径向分布导数，恰为负项。一般常权只乘一个固定正系数。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

**50.5 解。** 写 $s(t)=s_\kappa(t)^{N-1}$，体积比为 $Q(r)=\int_0^rHs/\int_0^rs$。由于 $H$ 非增，后续 $t>r$ 上 $H(t)\le H(r-)$，而 $H(r-)\le Q(r)$。故 $\int_r^R Hs\le Q(r)\int_r^Rs$，加到原积分即得 $Q(R)\le Q(r)$。若近基点严格递减，则在 $(0,\min(r,\epsilon))$ 的一段正测度集合上 $H(t)>H(r-)$，所以 $Q(r)>H(r-)$，后一段平均严格低于 $Q(r)$；$s>0$ 给 $Q(R)<Q(r)$。

上述严格性不要求 $H$ 在整个区间严格递减。给定 $r>0$，只需在 $(0,r)$ 中选取一段此前严格下降的正测度区间，该段的 $H$ 严格大于 $H(r-)$，而其余点的 $H$ 至少为 $H(r-)$。若 $r$ 已超过全部切割时刻，后段可为零，前段平均仍严格为正。

</div>

## 第五十一章

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

**51.1 解。** 由曲率假设，$\operatorname{Ric}(\gamma',\gamma')\ge(N-1)\kappa-q'+q^2/d$。代入指标型上界，积分的权重项为 $\int(q'\phi^2-q^2\phi^2/d)$。分部积分第一项为 $-2\int q\phi\phi'$，因为 $\phi$ 在端点零。于是
$$
 (n-1)\phi'^2-2q\phi\phi'-q^2\phi^2/d
 =(N-1)\phi'^2-(q\phi+d\phi')^2/d.
$$
减去 $(N-1)\kappa\phi^2$ 再积分，即得 (51.3)。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

**51.2 解。** 这里 $\kappa=5/(6-1)=1,\ d=3$，定理给 $\operatorname{diam}M<\pi$。若最短段长 $\pi$，正弦试探 $\phi=\sin t$ 使第一积分为零，平方项只能恒零，即 $q=-3\cot t$，积分给 $f(\gamma(t))=b-3\log\sin t$。它在端点趋于无穷，与权函数光滑矛盾。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

**51.3 解。** 普通 Ricci 为度量的 $(3-1)/2^2=1/2$ 倍，权函数为常数，故最大 $\kappa=(1/2)/(9-1)=1/16$。模型上界为 $4\pi$，实际直径为 $2\pi$，二者之比为二，满足严格不等式。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

**51.4 解。** 此处 $f=\lambda|x|^2/2$ 对应 $\lambda=2,d=N-n=4$，故 $\operatorname{Ric}_f=2g$；有限维张量矩阵为 $2I-x\otimes x$。非径向特征值都是二，径向特征值为 $2-|x|^2$；$x=0$ 时所有方向都是二。在 $|x|\ge\sqrt2$ 时不再正定，超过此半径则径向特征值为负。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

**51.5 解。** 模型密度为 $s_\kappa(t)^{N-1}=\sin^3t$，$V_{4,1}(\pi)=\int_0^\pi\sin^3t\,dt=4/3$，由关于 $\pi/2$ 的对称，$V_{4,1}(\pi/2)=2/3$。真实直径严格小于 $\pi$，故 $B(o,\pi)=M$；由相对体积界得 $\mu(M)\le a\,V_{4,1}(\pi)/V_{4,1}(\pi/2)=2a$。

由于实际直径已严格小于 $\pi$，公式可在 $R\uparrow\pi$ 时取连续极限，或者直接使用第五十一章延拓后的模型积分。

</div>

## 第五十二章

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

**52.1 解。** $a=e^x$，故 $da/a=dx$、$\nabla^2a/a=dx\otimes dx$，底平坦。式 (52.4) 给水平 $x,y$ 方向的 Ricci 值为 $-1,0$。圆的内在 Ricci 为零，(52.5) 给垂直值 $-\Delta a/a=-1$。总标量迹 $-1+0-1=-2$；用 (52.7) 代入 $|\nabla f|^2=1$ 亦为 $-2$。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

**52.2 解。** 底单位球面 $\operatorname{Ric}_g=(n-1)g$，假定 $n\ge2$，常数权重使 $df,\nabla^2f$ 为零，有限维张量保持为 $(n-1)g$。纤维的曲率和尺度导数均为零，故垂直 Ricci 为零。式 (52.1) 给总高维体积 $e^{-c}\operatorname{vol}_g(S^n)\operatorname{vol}_hK$，与底加权体积之比为 $\operatorname{vol}_hK$。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

**52.3 解。** 底函数沿垂直提升 $U$ 有 $Uu=0$。故 $\bar\nabla^2u(U,V)=U(Vu)-(\bar\nabla_UV)u=\bar g(U,V)\langle\nabla\log a,\nabla u\rangle$。换为垂直正交单位基，垂直块为 $-\langle\nabla f,\nabla u\rangle I_k/k$。交叉块为零，因为 $\bar\nabla_XU$ 垂直；水平块不变。对整个 Hessian 取迹得 $\Delta u-\langle\nabla f,\nabla u\rangle$，取平方范数得 $|\nabla^2u|^2+\langle\nabla f,\nabla u\rangle^2/k$。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

**52.4 解。** $\bar\Delta u=4-(-6)=10$；三个垂直 Hessian 特征值均为 $-(-6)/3=2$。题设底 Hessian 为 $2g$，故五个特征值均为二，平方范数为 $5\cdot4=20$，迹的平方除以维数为 $10^2/5=20$，等号成立。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

**52.5 解。** $a=e^{bx_1}$，$\nabla^2a/a=b^2dx_1\otimes dx_1$，故水平 $x_1$ 方向 Ricci 为 $-kb^2$，其余水平值为零。垂直值由 (52.5) 为 $-b^2-(k-1)b^2=-kb^2$。总标量为 $-k(k+1)b^2$；而 (52.7) 中 $\Delta f=0$、$|\nabla f|^2=k^2b^2$、$R_g=R_h=0$，也得到 $-(1+1/k)k^2b^2=-k(k+1)b^2$。

</div>

## 第五十三章

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

**53.1 解。** $\Delta u=1$，Hessian 为 $I_n/n$，平方范数为 $1/n$，Ricci 为零，故左端等于 $(n-1)\omega_nR^n/n$。边界上 $z=0,v=R/n,H=(n-1)/R$。右端为 $(n-1)R/n^2$ 乘边界面积 $n\omega_nR^{n-1}$，同样得到 $(n-1)\omega_nR^n/n$。计算验证了平均曲率取迹的规范。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

**53.2 解。** 边界 $\partial_\nu f=b$，所以 $H_f=n-1-b$。底 Ricci 零，$\nabla^2f=bI$，$df=b\,x\cdot dx$，故 $\operatorname{Ric}_f^N=bI-b^2 x\otimes x/(N-n)$（用 Euclidean 内积识别向量与余向量）。在单位球内，对于任意向量 $X$，$|\langle x,X\rangle|\le|X|$，从而张量至少为 $(b-b^2/(N-n))I$。题设 $0<b<N-n$ 保证系数正，可取 $\kappa=(b-b^2/(N-n))/(N-1)>0$。如果另有 $b\le n-1$，则边界 $H_f\ge0$，满足 Dirichlet 版本的全部条件；否则不能从此边界公式直接推出 (53.5)。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

**53.3 解。** 对正特征值 $\lambda$ 的 Neumann 特征函数，$v=0$，所以右侧边界项为 $\int_{\partial M}\mathrm{II}(\nabla_\partial z,\nabla_\partial z)d\sigma_f\ge0$。将 Green 恒等式 $\int|\nabla u|^2=\lambda\int u^2$ 代入 (53.4)，得 $0\le (N-1)\lambda(\lambda/N-\kappa)\int u^2$，于是 $\lambda\ge N\kappa$。若取等，必要条件是 $\langle\nabla f,\nabla u\rangle=(N-n)\lambda u/N$。绝对值非零极大点处，即使在边界，切向梯度为零，Neumann 条件也使法向导数为零，故左侧零、右侧非零，排除等号。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

**53.4 解。** 恒定正 $H_f=h$ 给 $\int_{\partial M}H_f^{-1}d\sigma_f=\sigma_f(\partial M)/h$。在光滑且 $N>n$ 的前提下，(53.6) 及其严格性推出 $\sigma_f(\partial M)>Nh\,\mu(M)/(N-1)$。无权 $N=n$ 的球有 $h=(n-1)/R$，所以右侧正好为 $n\omega_nR^{n-1}$，与面积相同；在该情形没有虚拟维额外平方带来的严格性。

对无权球的对照取 $N=n\ge2$，使正平均曲率及 $N-1$ 分母均有意义。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

**53.5 解。** 高度函数在赤道为零、半球内部为正，且 Hessian 的迹为 $\Delta u=-nu$，所以 $n$ 是 Dirichlet 特征值。单位球面的 Ricci 为 $(n-1)g$，赤道平均曲率为零。当 $n\ge2$ 时，普通 Reilly 公式结合 $|\nabla^2u|^2\ge(\Delta u)^2/n$ 给任一正 Dirichlet 特征值至少为 $n$，故该函数的特征值即第一特征值。$n=1$ 时此 Reilly 推导中的 $n-1$ 因子为零；取严格正的首 Dirichlet 特征函数 $\varphi_1$，Green 对称性给 $(\lambda_1-1)\int_M u\varphi_1\,dV_g=0$，内积严格为正，故仍有 $\lambda_1=1$。它自身 Hessian 纯迹，边界项为零，因此所有相关不等式取等。本章排除等号的条件是 $N>n$，并使用正的 $d=N-n$；这里 $d=0$，不适用该论证。

</div>

## 第五十四章

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

**练习 54.1 解。** 将权函数改为 $f+b$ 不改变 $\nabla f$，故 $L_f$、同迹的调和延拓及 $T_f$ 给出的外法向导数均不变（对偶配对相应采用新权重）。$q(z,z)$ 与 $\|z\|_\Sigma^2$ 同乘 $e^{-b}$，故 Rayleigh 商及所有 $\sigma_k$ 不变。

换成 $s^2g$ 时，Levi-Civita 联络不变，但 Laplace 算子与漂移项都用一个逆度量，故新的内部算子是 $s^{-2}L_f$；调和延拓不变。外单位法向从 $\nu$ 变为 $s^{-1}\nu$，新的 $T_f$ 是 $s^{-1}T_f$（先对光滑迹理解）。体能量乘 $s^{n-2}$，边界范数平方乘 $s^{n-1}$，也直接给 Rayleigh 商乘 $s^{-1}$，从 (54.3) 得所有 $\sigma_k$ 同乘 $s^{-1}$。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

**练习 54.2 解。** 记 $S_{n-1}$ 为单位球面面积。边界权重 $e^{-bR^2/2}$ 为常数，由反射对称性，$x_1$ 的迹的均值为零。由球面对称性，$n$ 个坐标函数的平方积分相等，且它们的平方和为 $R^2$。又 $|\nabla x_1|^2=1$，于是
$$
 \frac{E(x_1)}{\|\operatorname{Tr}x_1\|_\Sigma^2}
 =\frac{S_{n-1}\int_0^R e^{-br^2/2}r^{n-1}\,dr}
         {e^{-bR^2/2}(R^2/n)S_{n-1}R^{n-1}}
 =\frac n{R^{n+1}}\int_0^R e^{b(R^2-r^2)/2}r^{n-1}\,dr .
$$
当 $0\le r<R$ 时，指数因子小于 $1$，故 Rayleigh 商小于 $n R^{-n-1}(R^n/n)=1/R$。由 (54.2) 和 (54.4) 得所求。坐标函数并非加权调和延拓，因为 $L_fx_1=0-bx_1$ 不恒为零；实际调和延拓的能量严格小于此试探函数的能量。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

**练习 54.3 解。** 令两端边值为 $z_0,z_a$，设 $I=\int_0^a e^{bt}\,dt$。函数
$$
 U(t)=z_0+C\int_0^t e^{b\tau}\,d\tau,\qquad C=(z_a-z_0)/I
$$
满足 $U''-bU'=0$ 及相应边值，故按唯一性就是加权延拓。外法向导数分别为 $-C$ 与 $C e^{ba}$，所以该子空间在 $T_f$ 下不变。$z_0=z_a$ 是零特征空间。输出向量 $(-1,e^{ba})$ 的边界均值为零，因为两端的加权面积之比为 $1:e^{-ba}$；将这个向量代作输入，输出等于自身乘 $(1+e^{ba})/I$，给唯一正特征值。当 $b\ne0$，它等于 $b(e^{ba}+1)/(e^{ba}-1)$；当 $b\to0$，$I\to a$、分子趋于 $2$，极限为 $2/a$，也就是无漂移时的计算结果。

当 $b=0$ 时直接有 $I=a$，故该子空间的正特征值亦为 $2/a$。所得算子关于两个端点的加权面积内积自伴；因此该特征向量与常值向量正交，而不应将两个端点的无权均值误作加权均值。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

**练习 54.4 解。** 令 $v=\partial_\nu U_z$，于是 $L_fU_z=0$，并由边界 Green 公式得 $\int_\Sigma|\nabla_\Sigma z|^2\,d\sigma_f=\lambda\|z\|_\Sigma^2$。把这些条件和 $L_f^\Sigma z=-\lambda z$ 代入 (53.2)，右侧不大于零（左侧是两个非正量的和），但右侧至少为
$$
 \begin{aligned}
 h\|v\|_\Sigma^2-2\lambda(v,z)_\Sigma+c\lambda\|z\|_\Sigma^2
 &=h\|v-(\lambda/h)z\|_\Sigma^2+
       (c\lambda-\lambda^2/h)\|z\|_\Sigma^2 .
 \end{aligned}
$$
故 $c\lambda-\lambda^2/h\le0$，由 $\lambda>0$ 得 $\lambda\ge hc$。无权球上 $c=1/R$、$h=(n-1)/R$；一次球谐的 $\lambda=(n-1)/R^2=hc$，且 $v=z/R=(\lambda/h)z$，确实取等。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

**练习 54.5 解。** 令 $U=U_z$。Green 公式给 $E(U)=\int_\Sigma z\partial_\nu U\,d\sigma_f=\sigma\|z\|_\Sigma^2$。在 (53.2) 中，左侧至多为 $-K E(U)$，右侧至少为 $h\sigma^2\|z\|_\Sigma^2+(c-2\sigma)d(z,z)$，这里 $d(z,z)=\int_\Sigma|\nabla_\Sigma z|^2\,d\sigma_f$。移项得到
$$
 (2\sigma-c)d(z,z)\ \ge\ (K\sigma+h\sigma^2)\|z\|_\Sigma^2.
$$
由 (54.5)，$2\sigma-c>0$，所以可以除以它和正的 $\|z\|_\Sigma^2$。在无权球的坐标模式上取 $K=0$、$\sigma=c=1/R$、$h=(n-1)/R$，所得下界为 $(n-1)/R^2$，确等于该模式的边界 Laplace 特征值，也就是所求能量比。

</div>

## 第五十五章

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

**练习 55.1 解。** 对 $\ell$ 次球谐，上一章给 $T_0$ 的作用为乘 $\ell/R$，第三十九章给边界的 $P$ 作用为乘 $\ell(\ell+n-2)/R^2$。由于球谐完备，全部特征值按次数写为
$$
 \frac{\ell}{R}+\beta\frac{\ell(\ell+n-2)}{R^2},\qquad
 \ell=0,1,\ldots ,
$$
重数为相应次数球谐空间的维数。第一项关于次数严格递增，第二项非减，故前两个不同的正特征值对应 $\ell=1,2$，分别为 $1/R+\beta(n-1)/R^2$、$2/R+2n\beta/R^2$。一次球谐同时实现 $\sigma_1=1/R$ 和 $\lambda_*=(n-1)/R^2$，故第一正值等于两项下界之和。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

**练习 55.2 解。** 若总下界取等，对一个归一零均值的最小者 $z$ 展开偏差，
$$
 0=w_1(\beta)-\sigma_1-\beta\lambda_*
   =[q(z,z)-\sigma_1]+\beta[d(z,z)-\lambda_*].
$$
各括号内的差均非负，且 $\beta>0$，故两项差都为零。若存在同时达到两个最小值的函数，将它代入任意正 $\beta$ 的变分式，即得相反方向的上界。取等条件仅涉及两种能量是否存在公共极小元，因此对所有正 $\beta$ 同时成立，或者对所有正 $\beta$ 均不成立。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

**练习 55.3 解。** 由 (55.6)，两支相遇时
$$
 \beta=r^2\left(\frac2a-\frac1r\tanh\frac a{2r}\right)
       =r(1/x-\tanh x),\qquad x=a/(2r)>0 .
$$
因此正阈值存在恰在 $x\tanh x<1$ 时。若 $x\tanh x=1$，相遇只在 $\beta=0$，正系数下常值反号支已是唯一最低支；若 $x\tanh x>1$，即使 $\beta=0$ 它也更低。在有正阈值的情形，阈值以下是 $m=1$ 同号端面模式最低，基函数 $\cos\theta$、$\sin\theta$ 给重数 $2$。阈值以上是常值反号模式，重数 $1$。阈值处两空间独立而同谱，且其他角频率或同频反号支严格更高，故重数为 $3$。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

**练习 55.4 解。** 为区分度量写 $w_k(g,\beta)$。令 $g'=s^2g$。由练习 54.1，内部调和延拓不变，$q_{g'}=s^{n-2}q_g$。边界的切向梯度平方乘 $s^{-2}$，面积乘 $s^{n-1}$，故 $d_{g'}=s^{n-3}d_g$。对固定 $z\ne0$，
$$
 \frac{q_{g'}(z,z)+\beta d_{g'}(z,z)}{\|z\|_{\Sigma,g'}^2}
 =s^{-1}\frac{q_g(z,z)+(\beta/s)d_g(z,z)}{\|z\|_{\Sigma,g}^2}.
$$
等比例伸缩不改变 Sobolev 子空间，最小最大式给 $w_k(s^2g,\beta)=s^{-1}w_k(g,\beta/s)$。再用系数 $s\beta$ 代替式左边的 $\beta$，得到 $w_k(s^2g,s\beta)=s^{-1}w_k(g,\beta)$。$\beta=0$ 时用 $H^{1/2}$，同一算式退回 Steklov 缩放律。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

**练习 55.5 解。** $\lambda_*=0$，$\mathcal E_*$ 由两分支上的常数 $c_0,c_1$ 满足 $A_0 c_0+A_1 c_1=0$ 给出。由线性及唯一性，延拓为 $c_0+(c_1-c_0)u$，所以 $q(z,z)=(c_1-c_0)^2\mathcal C_f$。另一方面，零均值约束给
$$
 A_0c_0^2+A_1c_1^2=\frac{A_0A_1}{A_0+A_1}(c_1-c_0)^2 .
$$
取边界范数为 $1$，由 (55.5) 得
$$
 \lim_{\beta\to\infty}w_1(\beta)=\mathcal C_f(1/A_0+1/A_1).
$$
无权圆筒上两端面积（圆周长度）同为 $A=2\pi r$，边值由 $u=t/a$ 延拓，$\mathcal C_0=(1/a^2)(aA)=A/a$，所以极限为 $2/a$，与 (55.6) 一致。

由于两个分支的边值不同且内部连通，$\mathcal C_f>0$；这也与 (55.5) 中 $\mu_*\ge\sigma_1>0$ 一致。

</div>

## 第五十六章

<div data-mb-solution="ch56-ex01-answer" data-mb-for="ch56-ex01">

**练习 56.1 解。** 拉回到 $D$ 后，环境函数的值变成 $\psi\circ\Phi_t$，而加权体测度拉回因子的导数为 $\operatorname{div}_fV$。于是
$$
 \left.\frac d{dt}\right|_0\int_{D_t}\psi\,d\mu
  =\int_D[V(\psi)+\psi\operatorname{div}_fV]\,d\mu
  =\int_D\operatorname{div}_f(\psi V)\,d\mu
  =\int_\Sigma\psi\rho\,d\sigma_f.
$$
这里 $\ell'_0(\psi)$ 仅对拉回体测度求导，对应向 $D_t$ 随流运输的函数 $\psi\circ\Phi_t^{-1}$，故不含 $V(\psi)$ 项。而 $u'_0$ 表示经域变分重新求解的扭转函数在固定坐标中的导数；本题的环境函数 $\psi$ 则预先给定，无须重新求解方程。

</div>

<div data-mb-solution="ch56-ex02-answer" data-mb-for="ch56-ex02">

**练习 56.2 解。** 把 $D_1$ 上的极大者 $u_1$ 延拓为 $D_2$ 上的零延拓 $\widetilde u_1$。它属于 $H^1_0(D_2)$：用 $D_1$ 内光滑紧支撑函数逼近 $u_1$，然后将这些函数视为 $D_2$ 上的函数，估计保持不变。于是
$$
 \mathcal T_f(D_2)\ge 2\int_{D_2}\widetilde u_1\,d\mu-
             \int_{D_2}|\nabla\widetilde u_1|^2\,d\mu=\mathcal T_f(D_1).
$$
若取等，$\widetilde u_1$ 就是 $D_2$ 上的唯一极大者，因而满足其弱扭转方程。然而取支撑在非空开集 $D_2\setminus\overline{D_1}$ 中且不恒零的非负光滑测试函数，弱式左边为零，右边是正的积分，矛盾。因此不等式严格。

</div>

<div data-mb-solution="ch56-ex03-answer" data-mb-for="ch56-ex03">

**练习 56.3 解。** 由旋转保持方程与边值且解唯一，$u=u(r)$。对 $r>0$ 令 $A(r)=r^{n-1}e^{-F(r)}$；径向方程为 $(A(r)u'(r))'=-A(r)$。中心光滑性及 $n\ge2$ 给 $A(r)u'(r)\to0$（$r\downarrow0$），故
$$
 \partial_\nu u=u'(R)=-\frac{\int_0^R A(s)\,ds}{A(R)}.
$$
写 $S_{n-1}=n\omega_n$ 为单位球面面积，应用 (56.3) 时 $\rho=1$，故
$$
 \frac{d}{dR}\mathcal T_f(B_R)
   =S_{n-1}A(R)\,[u'(R)]^2
   =S_{n-1}\frac{(\int_0^R A(s)\,ds)^2}{A(R)}.
$$
若 $F=0$，则 $u'(R)=-R/n$，并得到 $\omega_n R^{n+1}/n$，与正文的无权计算一致。

</div>

<div data-mb-solution="ch56-ex04-answer" data-mb-for="ch56-ex04">

**练习 56.4 解。** 固定权重时，平移 $\Phi_t(x)=x+t e_1$ 拉回 Euclidean 度量不变，权重密度统一乘 $e^{-bt}$。弱方程两边乘同一个因子，故拉回扭转解不变；刚度等于 $e^{-bt}\mathcal T_f(D)$。用 $\rho=\langle e_1,\nu\rangle$ 代入 (56.3)，于是

环境平移的生成场可在包含区域闭包及其充分小平移的紧邻域上保持为 $e_1$，再在外部截断，故可使用第五十六章紧支撑变形场的公式。
$$
 \int_\Sigma \langle e_1,\nu\rangle\,(\partial_\nu u)^2\,d\sigma_f
     =-b\mathcal T_f(D).
$$
若权重随区域运动，$f_t\circ\Phi_t=f$，拉回密度也不变，故刚度恒为 $\mathcal T_f(D)$。只有 $b=0$ 时两个变化律相同；事实上 $\mathcal T_f(D)>0$，因为它等于非零解的能量，而零函数不满足右端为 $1$ 的方程。

</div>

<div data-mb-solution="ch56-ex05-answer" data-mb-for="ch56-ex05">

**练习 56.5 解。** 写 $A=\operatorname{Vol}(Y)>0$。函数 $u(s,y)=s(a-s)/2$ 满足 $-L_0u=-u''=1$ 及两端为零，所以由唯一性它就是扭转函数。积分得 $\mathcal T_0(D)=Aa^3/12$。两个端面以速度 $p,q$ 向外时，新长度为 $a+t(p+q)$，于是直接求导得 $Aa^2(p+q)/4$。两端外法向相反，$s=0$ 时 $\partial_\nu u=-u'(0)=-a/2$，$s=a$ 时 $\partial_\nu u=u'(a)=-a/2$；代入 (56.3) 也得 $Aa^2(p+q)/4$。

</div>

## 第五十七章

<div data-mb-solution="ch57-ex01-answer" data-mb-for="ch57-ex01">

**练习 57.1 解。** 令 $c\in\mathbb R^n$ 为任意常向量。平移将 $D$ 的调和函数、边界测度和外法向导数等距搬到 $D+tc$，因此 Steklov 谱保持不变。选取光滑紧支撑的 $V$，使它在包含 $\overline D$ 的邻域内为 $c$；由紧性，在充分小的 $t$ 内，原区域点的流始终在这一邻域，故确实给出 $D+tc$。此时 (57.2) 的 $\rho=c\cdot\nu$，导数为零，得到 $c$ 和所求向量积分的内积为零。因为 $c$ 任意，该向量积分为零。

</div>

<div data-mb-solution="ch57-ex02-answer" data-mb-for="ch57-ex02">

**练习 57.2 解。** 在缩放 $D\mapsto(1+t)D$ 的拉回坐标中，Euclidean 度量乘 $(1+t)^2$。由练习 54.1，特征值变为 $\sigma/(1+t)$，导数为 $-\sigma$。该缩放和 $x\mapsto e^t x$ 在 $t=0$ 的速度同为 $V(x)=x$；把后者的生成场截断到 $\overline D$ 外，得到相同的一阶域变分且 $\rho=x\cdot\nu$，所以代 (57.2) 即为所求。

在球上，$x\cdot\nu=R$、$\sigma=1/R$、$H=(n-1)/R$，归一的一次球谐满足 $\int_\Sigma|\nabla_\Sigma z|^2\,d\sigma=(n-1)/R^2$。故边界积分为 $R[(n-1)/R^2-1/R^2-(n-1)/R^2]=-1/R=-\sigma$。球的一次球谐空间为 $n$ 维，上述等式由直接计算获得，并未对重特征值应用单重分支定理。

</div>

<div data-mb-solution="ch57-ex03-answer" data-mb-for="ch57-ex03">

**练习 57.3 解。** 写 $I(a)=\int_0^a e^{bs}\,ds$、$E=e^{ba}$。由练习 54.3，$\sigma=(1+E)/I$，迹向量与 $(-1,E)$ 成比例。若 $Y$ 的无权体积为 $A$，两端的加权面积是 $A$ 与 $A/E$，因而归一后 $a$ 端承载的平方范数为
$$
 \frac{(A/E)E^2}{A+(A/E)E^2}=\frac E{1+E}.
$$
$a$ 端的外法向是 $+\partial_s$，故 $H=0$、$H_f=-b$。又迹在端面恒定，(57.2) 给
$$
 \sigma'(a)=(-\sigma^2+b\sigma)\frac{E}{1+E}
                 =\frac{E(bI-1-E)}{I^2}=-\frac{2E}{I^2},
$$
其中 $bI=E-1$，该恒等式也涵盖 $b=0$。直接对 $(1+E)/I$ 求导，用 $E'=bE$、$I'=E$ 正好给同一结果。$b=0$ 时 $I=a$、$E=1$，所以导数为 $-2/a^2$。

</div>

<div data-mb-solution="ch57-ex04-answer" data-mb-for="ch57-ex04">

**练习 57.4 解。** 写 $G=|\nabla_\Sigma z|^2-(\sigma^2+\sigma H_f)z^2$，记 $\overline G=(\int_\Sigma G\,d\sigma_f)/\int_\Sigma 1\,d\sigma_f$。一阶保体积等价于 $\int_\Sigma\rho\,d\sigma_f=0$；若 $G$ 全局常值，则 (57.2) 给零导数。反过来，选择 $\rho=G-\overline G$，它在边界光滑且可通过法向邻域延拓，满足一阶保体积。由 (57.2)，零导数等于 $\int_\Sigma (G-\overline G)^2\,d\sigma_f$，使 $G$ 在全边界恒等于 $\overline G$。各分支的常数若不同，用同一个速度仍可得到正积分，因此仅分别恒定不够。

</div>

<div data-mb-solution="ch57-ex05-answer" data-mb-for="ch57-ex05">

**练习 57.5 解。** 拉回已无需移动坐标，只把两种积分密度分别乘 $e^{-t h}$。两型再次在算子范数下 $C^1$，故第五十七章的单重隐函数论证仍适用。求导 $a_t(u_t,u_t)=\sigma_t$ 与 $b_t(u_t,u_t)=1$ 后消去 $u'_0$，得到
$$
 \sigma'_0=-\int_D h|\nabla u|^2\,d\mu
               +\sigma\int_\Sigma h z^2\,d\sigma_f .
$$
若 $h$ 为常数，则用 $\int_D|\nabla u|^2\,d\mu=\sigma$、$\int_\Sigma z^2\,d\sigma_f=1$ 得零，和练习 54.1 一致。若 $h\ge0$ 且支撑在内部，边界项为零，导数非正；严格为负恰在积分中的连续函数 $h|\nabla u|^2$ 在某点为正时，即 $\{h>0\}$ 中有 $\nabla u\ne0$ 的点。因为测度有光滑正密度，这个逐点条件等价于积分严格为正。

这已给出严格性的充要条件，不需假定任意给定的非零 $h$ 都使积分严格为正；若需从任意内部开集上的非零 $h$ 推出严格性，还可使用相应椭圆方程的唯一延拓，但本题证明未使用该额外定理。

</div>

## 第五十八章

<div data-mb-solution="ch58-ex01-answer" data-mb-for="ch58-ex01">

**练习 58.1 解。** 由 (58.2)，第一个簇成员有双侧导数就要求 $\gamma_1=\gamma_m$。由于中间各值都夹在二者之间，这等价于全部 $\gamma_i$ 相同。实对称矩阵可正交对角化，因此这等价于 $C=\gamma_1 I$。反之，矩阵为标量倍时每个成员的两侧导数都等于该标量。全部导数同时为零，当且仅当这个标量为零，即 $C=0$。

</div>

<div data-mb-solution="ch58-ex02-answer" data-mb-for="ch58-ex02">

**练习 58.2 解。** 令尺度为 $1+t$，把函数随区域缩放。梯度平方乘 $(1+t)^{-2}$，体积乘 $(1+t)^n$，而边界面积乘 $(1+t)^{n-1}$，故 $a_t=(1+t)^{n-2}a_0$、$b_t=(1+t)^{n-1}b_0$。在选定的簇上，$b_0(u_i,u_j)=\delta_{ij}$，$a_0(u_i,u_j)=\sigma\delta_{ij}$。于是
$$
 C_{ij}=[(n-2)-(n-1)]\sigma\delta_{ij}=-\sigma\delta_{ij}.
$$
因此该谱簇各成员的左右导数均为 $-\sigma$。事实上，各有序特征值均精确变为 $\sigma/(1+t)$（见练习 54.1，或直接计算两种型的比值），其在零点的导数为 $-\sigma$。

</div>

<div data-mb-solution="ch58-ex03-answer" data-mb-for="ch58-ex03">

**练习 58.3 解。** 第 58.3 节的同号端面特征函数在两端的迹相同，切向梯度的内积也相同；两端面积元相等且都满足 $H=0$。把速度一正一负代入 (58.4)，每一对矩阵元的上下端积分恰好抵消。因此 $C=0$，由 (58.2)，两个有序正谱值均为 $\sigma+o(|t|)$。不能由这个一阶结论推断二者仍然相等。

</div>

<div data-mb-solution="ch58-ex04-answer" data-mb-for="ch58-ex04">

**练习 58.4 解。** 两个对角项都含 $\sin2\theta$ 与只含常数及 $\cos2\theta$ 的因子相乘，积分为零。非对角元为
$$
 -\frac{r^{-2}+\sigma^2}{A}\int_{S_r^1}
       \sin\theta\cos\theta\sin2\theta\,d\sigma
 =-\tfrac14(r^{-2}+\sigma^2)=-c .
$$
故 $C$ 的两个对角元为零，两个非对角元均为 $-c$。组合 $(z_1+z_2)/\sqrt2$ 对应 $-c$，$(z_1-z_2)/\sqrt2$ 对应 $+c$。因为 $\sin2\theta=\cos(2(\theta-\pi/4))$，把原角度改为 $\theta-\pi/4$ 后，较低斜率的模式就是新角度的余弦，较高的则是正弦（整体符号无关），与正文一致。

</div>

<div data-mb-solution="ch58-ex05-answer" data-mb-for="ch58-ex05">

**练习 58.5 解。** 第 58.2 节到 (58.3) 的算子论证只需要正型及一阶展开，因此对固定区域的光滑权重变分也适用。在这里 $b'_0=0$，$a'_0(u_i,u_j)=-\int_D h\langle\nabla u_i,\nabla u_j\rangle\,d\mu$，故 $C$ 为负半定；其所有斜率非正。

要得到负定，考虑给定谱簇在 $b_0$ 范数下的单位球面。每个单位元 $u$ 非常数，且在某个内部点 $x$ 满足 $\nabla u(x)\ne0$；否则连通性给出常数，与正特征值矛盾。对每个内部点，具有这一性质的集合在有限维球面上是开的，因为点态导数是系数的线性函数。由紧性可取有限个点 $x_1,\ldots,x_l$，使这些开集覆盖单位球面。取在每个 $x_i$ 为正的非负光滑内部支撑函数 $h$，例如把有限个小邻域内的凸起函数相加。每个非零 $u$ 都在某处同时满足 $h>0$ 与 $|\nabla u|>0$，因而 $\int_D h|\nabla u|^2\,d\mu>0$。于是该 $C$ 负定，所有斜率严格为负。

该构造利用有限维性而不依赖唯一延拓。也可把正定性的常数具体表为单位球面上连续函数 $u\mapsto\int_D h|\nabla u|^2\,d\mu$ 的严格正最小值。

</div>

## 第五十九章

<div data-mb-solution="ch59-ex01-answer" data-mb-for="ch59-ex01">

**练习 59.1 解。** 线性映射的行列式为 $\prod_i e^{c_i t}=1$，故体积不变。在原球面上，速度第 $i$ 分量为 $c_i R\theta_i$，法向速度 $\rho=R\sum_i c_i\theta_i^2$。区域附近用这个线性向量场、外部用光滑截断，就可直接应用 (59.3)。由反射，对非对角元积分为零；对第 $i$ 个对角元，使用第 59.3 节的四阶平均，
$$
 \frac1A\int_\Sigma \rho\theta_i^2\,d\sigma
   =\frac R{n(n+2)}\left(3c_i+\sum_{k\ne i}c_k\right)
   =\frac{2R c_i}{n(n+2)}.
$$
故各矩阵特征值为 $-2(n+1)c_i/[(n+2)R]$。最低谱值的右导数是这些量中最小者，即 $-\frac{2(n+1)}{(n+2)R}\max_i c_i$；左导数是最大者，即 $-\frac{2(n+1)}{(n+2)R}\min_i c_i$。全为零时两者都为零；否则零和约束使 $\max_i c_i>0>\min_i c_i$。

</div>

<div data-mb-solution="ch59-ex02-answer" data-mb-for="ch59-ex02">

**练习 59.2 解。** 面积元在对径映射下不变，$\rho$ 和 $\rho\theta_i\theta_j$ 都是奇函数，故 (59.3) 中所有积分为零。若整体以常向量 $a$ 平移，法向速度为 $a\cdot\theta$，符合条件，且等距平移确实保持全部谱值。

一阶矩阵仅由 $t=0$ 时的速度决定，不能确定二阶变化。例如令 $D_t=B_{R+t^2}$，则在 $t=0$ 时速度为零（属于反对称速度的特例），故一阶矩阵为零，但 $\sigma_1(t)=1/(R+t^2)$ 在 $t\ne0$ 时不同于 $1/R$。平移时谱不变来自等距性，而非仅凭一阶导数为零。

上例是光滑的域族，但未必是固定自治向量场生成的流。若要求严格沿第五十六章的自治流变形，可在球的邻域取 $V(x)=x_2^2 e_1$，在外部用光滑截断变成紧支撑场。对充分小的 $t$，流在球上为 $\Phi_t(x)=(x_1+t x_2^2,x_2,\ldots,x_n)$，Jacobian 行列式恒为一，故体积保持。其初始法向速度 $\rho=R^2\theta_1\theta_2^2$ 为奇函数，所以 $C=0$。然而 $t\ne0$ 时，球的各平行于第一坐标轴的截线中点随 $x_2$ 变化为 $t x_2^2$；任意球的这些截线中点的第一坐标均为同一个常数。因此变形后的区域不是球，且由 59.1 节的严格等号刻画有 $\sigma_1(D_t)<1/R$。这同时提供了实际保体积自治流的一阶不变而谱值不恒定的例子。

</div>

<div data-mb-solution="ch59-ex03-answer" data-mb-for="ch59-ex03">

**练习 59.3 解。** 记 $A=\int_{\partial D}1\,d\sigma>0$、$c=A^{-1}\int_{\partial D} x\,d\sigma$。展开平方并用 $\int_{\partial D}(x-c)\,d\sigma=0$，
$$
 \int_{\partial D}|x-a|^2\,d\sigma
       =\int_{\partial D}|x-c|^2\,d\sigma+A|c-a|^2.
$$
右端第二项只在 $a=c$ 时为零，故极小点唯一。逐个使用坐标 $x_i-a_i$ 时，迹的积分是 $A(c_i-a_i)$；若 $a\ne c$，至少有一项不为零，不能对该项直接应用零边界均值的 Rayleigh 原理。正确做法是先从坐标函数减去它的边界均值，相当于重新以 $c$ 为中心。

</div>

<div data-mb-solution="ch59-ex04-answer" data-mb-for="ch59-ex04">

**练习 59.4 解。** 区域关于原点对称，故边界质心为零。体积是 $\omega_n(b^n-a^n)$，而两个球面的距离平方积分之和是 $n\omega_n(b^{n+1}+a^{n+1})$。由 (59.1)，
$$
 \sigma_1(D)\le \frac{b^n-a^n}{b^{n+1}+a^{n+1}}<\frac1b.
$$
等体积球的半径满足 $R^n=b^n-a^n$，所以 $R<b$，其首个正值 $1/R$ 还严格大于 $1/b$。因此这个直接试探已给出比等体积球上界更强的不等式。

</div>

<div data-mb-solution="ch59-ex05-answer" data-mb-for="ch59-ex05">

**练习 59.5 解。** 在 (59.2) 的第一项中限制到 $D\setminus B_{R+\delta}$，则 $r-R\ge\delta$，所以下界至少为 $\delta q$。第二项非负，故
$$
 \int_D r\,dx\ge\int_{B_R}r\,dx+\delta q,
$$
再用边界二阶矩的散度估计及 (59.1) 得
$$
 \sigma_1(D)\le
 \frac{n|D|}{n\omega_nR^{n+1}+(n+1)\delta q}.
$$
当 $q=0$ 时退回原先的球上界，不能由此断言该上界取等。例如对 $B_R$ 作充分小的非平凡定体积椭球变形（练习 59.1），其边界质心仍为原点，且整个椭球包含于 $B_{R+\delta}$，但区域并非球。

</div>

## 第六十章

<div data-mb-solution="ch60-ex01-answer" data-mb-for="ch60-ex01">

**练习 60.1 解。** 在二维，$dV_{g'}=e^{2\omega}dV_g$，而梯度平方范数用逆度量，故 $|\nabla_{g'}u|_{g'}^2=e^{-2\omega}|\nabla_gu|_g^2$。因此两种内部能量相同；在同一个迹约束中最小化，调和延拓也相同。边界只有一维，$ds_{g'}=e^\omega ds_g$，故 $g'$ 的 Rayleigh 商及零均值约束恰对应 $g$ 下边界密度 $\varrho=e^{\omega|_{\partial M}}$ 的问题。两个型的最小最大表述相同，因而全部谱值一致。点态条件也可核对：$\nu_{g'}=e^{-\omega}\nu_g$，所以 $\partial_{\nu_{g'}}u=\sigma u$ 等价于 $\partial_{\nu_g}u=\sigma e^\omega u$。

在紧曲面上光滑 $\omega$ 有界，因此保角变换前后的 Sobolev 空间相同且范数等价；上述变分比较适用于整个形式定义域，并非仅在光滑函数上比较。

</div>

<div data-mb-solution="ch60-ex02-answer" data-mb-for="ch60-ex02">

**练习 60.2 解。** 对 $m\ge1$ 的模式 $\cos(m\theta)$ 或 $\sin(m\theta)$，调和延拓乘径向因子 $(s/R)^m$（$s$ 是到圆心的距离），故边界外导数等于边界值乘 $m/R$。边界条件是 $\partial_\nu U=\sigma c z$，所以谱值为 $m/(cR)$。圆周模式按 Fourier 定理在加权边界 $L^2$ 完备，各个正值的重数为 $2$；零值由常数给出且为单重。总质量为 $\mathcal L=2\pi cR$，因此 $\sigma_1\mathcal L=2\pi$。

</div>

<div data-mb-solution="ch60-ex03-answer" data-mb-for="ch60-ex03">

**练习 60.3 解。** 商法则给 $m_a'(z)=(1-|a|^2)/(1-\overline a z)^2$，故 $\varrho(\zeta)=(1-|a|^2)/|1-\overline a\zeta|^2$。在圆周作变量替换 $\eta=m_a(\zeta)$，有 $ds_\eta=|m_a'(\zeta)|ds_\zeta$，所以总质量为 $2\pi$，推前密度恒为 $1$。由 (60.2)，此变换保持内部能量，且它保持相应的边界范数。因而谱与无权单位盘完全相同：常数给单重 $0$，每个正整数 $m$ 给重数 $2$ 的特征值 $m$。其特征函数可把无权模式的调和延拓与 $m_a$ 复合得到。

</div>

<div data-mb-solution="ch60-ex04-answer" data-mb-for="ch60-ex04">

**练习 60.4 解。** 权重在 $\theta\mapsto\theta+\pi$ 下不变，而 $\cos\theta,\sin\theta$ 在这一变换下反号，因此这两个试探函数的加权边界平均为零。圆盘上对应的两个坐标函数能量都为 $\pi$。利用 $\cos^2\theta=(1+\cos2\theta)/2$ 与 $\sin^2\theta=(1-\cos2\theta)/2$，两个加权范数平方分别为 $\pi(1+\epsilon/2)$、$\pi(1-\epsilon/2)$。取二者中较大的分母，得到 $\sigma_1\le(1+|\epsilon|/2)^{-1}<1$。总质量仍为 $2\pi$，故这严格优于只使用 (60.3) 所得到的 $\sigma_1\le1$。

</div>

<div data-mb-solution="ch60-ex05-answer" data-mb-for="ch60-ex05">

**练习 60.5 解。** 将测度除以其总质量，并分离质量为 $p$ 的原子。对于任意 $a$，由于 $|m_a|=1$ 在圆周上成立，原子对平均向量的贡献长度为 $p$，其余部分的贡献长度至多为 $1-p$。由反向三角不等式，平均向量的长度至少为 $2p-1>0$，故不存在平衡参数。第 60.2 节的无原子假设用于参数趋近圆周一点时忽略该单点的质量；本题不满足该假设。

</div>

## 第六十一章

<div data-mb-solution="ch61-ex01-answer" data-mb-for="ch61-ex01">

**练习 61.1 解。** 写 $c_m=\coth(ma)$。因 $\coth^2(ma)-\operatorname{csch}^2(ma)=1$，广义行列式为
$$
 \det(T_m-sW)=pq s^2-m(p+q)c_m s+m^2 .
$$
所以两个正根是
$$
 s_m^\pm=\frac{m}{2pq}\left[(p+q)c_m
                   \ \pm\sqrt{(p+q)^2c_m^2-4pq}\right].
$$
因为 $c_m>1$，判别式严格为正；根的和与积均为正。若 $p=q$，则 $W=p I$，可直接取 $T_m$ 的同号、反号端面方向，得到 $m\tanh(ma/2)/p$ 与 $m\coth(ma/2)/p$；在上式中用 $\sqrt{c_m^2-1}=\operatorname{csch}(ma)$ 也一样。

为避免两正根相减造成消差，也可将较小根写为 $s_m^-=2m/[(p+q)c_m+\sqrt{(p+q)^2c_m^2-4pq}]$。该式由分子有理化得到。

</div>

<div data-mb-solution="ch61-ex02-answer" data-mb-for="ch61-ex02">

**练习 61.2 解。** 取 $m=1,p=r,q=1$，将上一题较小根的分子有理化，令 $h=(1+r)\coth a$，则
$$
 s_1^-=\frac{2}{h+\sqrt{h^2-4r}},\qquad
 h=\frac{1+r^2}{1-r}.
$$
由 $h=1+r+2r^2+O(r^3)$ 得 $h^2-4r=1-2r+5r^2+O(r^3)$。在 $1$ 附近作平方根的 Taylor 展开，得到 $\sqrt{h^2-4r}=1-r+2r^2+O(r^3)$。因此分母为 $2+4r^2+O(r^3)$，故 $s_1^-=1-2r^2+O(r^3)$。又 $s_{\mathrm c}=(1+1/r)/\log(1/r)\to\infty$（$r\log(1/r)\to0$），由 (61.3)，充分小的 $r$ 满足 $\sigma_1=s_1^-$。乘以总周长后得到
$$
 \frac{\sigma_1|\partial D_r|}{2\pi}
 =(1+r)s_1^-=1+r-2r^2+O(r^3)>1
$$
对足够小的正 $r$ 成立。

</div>

<div data-mb-solution="ch61-ex03-answer" data-mb-for="ch61-ex03">

**练习 61.3 解。** 令 $r=e^{-a}\uparrow1$。此时 $h=(1+r)\coth a\sim 2/a$，且 $\sqrt{h^2-4r}/h\to1$。于是上题的有理化表达式给 $s_1^-\sim a/2$。零频率正根 $s_{\mathrm c}=(1+1/r)/a\sim2/a$，两者比值 $s_1^-/s_{\mathrm c}\sim a^2/4\to0$，故小 $a>0$ 时由 (61.3) 确实取 $s_1^-$。总周长为 $2\pi(1+r)\sim4\pi$，所以 $\sigma_1(D_r)\sim a/2$，$\sigma_1(D_r)|\partial D_r|\sim2\pi a$。

</div>

<div data-mb-solution="ch61-ex04-answer" data-mb-for="ch61-ex04">

**练习 61.4 解。** 对 $p=q=1$，(61.3) 化为 $\min\{2/a,\tanh(a/2)\}$。两支分别严格递减与严格递增，在 $a_*=2x_*$ 处相交，其中 $x_*\tanh x_*=1$。由 $x\tanh x$ 在 $x>0$ 上从零严格增至无穷，知正根存在且唯一。最小值作为长度的函数先严格增加后严格减少，故最大值在 $a_*$ 处达到。由于 $2\tanh2>1$，有 $x_*<2$，故相应 $\sigma_1=1/x_*>1/2$，乘以 $2\pi(p+q)=4\pi$ 后严格大于 $2\pi$。

</div>

<div data-mb-solution="ch61-ex05-answer" data-mb-for="ch61-ex05">

**练习 61.5 解。** 写 $s=pq\in(0,1]$、$c=\coth a$。由 (61.2) 与一次模式的根式，两个候选分别为
$$
 \frac{2}{a s},\qquad \frac{1}{c+\sqrt{c^2-s}}.
$$
第一项随 $s$ 严格递减并在 $s\downarrow0$ 时趋于无穷；第二项随 $s$ 严格递增且保持有限。若 $a\le a_*$，在 $s=1$ 时第一项 $2/a$ 仍不小于第二项 $\tanh(a/2)$，所以在整个区间最小值由第二项给出，最大在 $s=1$ 即 $p=q=1$。

若 $a>a_*$，在 $s=1$ 时第一项反而较小，所以在 $(0,1)$ 内恰有一次相遇；较小值先严格增加后严格减小，故相遇点是唯一最优乘积。将此处的一次根 $2/(as)$ 代入广义特征多项式 $s\lambda^2-2c\lambda+1=0$，得到
$$
 pq=s=\frac{4c}{a}-\frac4{a^2}.
$$
这里由已证明的相遇保证它落在 $(0,1)$ 且确为较小根对应的解。两种端面密度是 $1\pm\sqrt{1-s}$，无序地确定。

若取 $a=a_*$，临界交点恰在 $s=1$，故仍为唯一无序密度对 $p=q=1$。边界 $s=0$ 不属于正密度条件；在较长圆筒的情形，已证明的无穷与有限端点极限及严格单调性保证最优在内部达到。

</div>

## 第六十二章

<div data-mb-solution="ch62-ex01-answer" data-mb-for="ch62-ex01">

**练习 62.1 解。** 用 $H^1(M)$ 及体 $L^2$ 配对代替第五十七章的带边界空间及边界配对。由于 $H^1(M)$ 紧嵌入 $L^2(M)$，且第一正值单重，原来的算子与隐函数论证适用；Dirichlet 能量型和 $L^2$ 型的和仍给等价 $H^1$ 范数。现在 $a_t=a_0$（二维保角不变），$b_t(v,w)=\int_M vw e^{2t h}\,dA_g$。用 $\int_M u^2\,dA_g=1$ 归一特征函数，沿分支求导并消去特征函数导数，得
$$
 \lambda'_1(0)=a'_0(u,u)-\lambda_1 b'_0(u,u)
            =-2\lambda_1\int_M h u^2\,dA_g.
$$
同时 $\mathcal A'(0)=2\int_M h\,dA_g$，所以
$$
 (\lambda_1\mathcal A)'(0)
   =2\lambda_1\int_M h(1-\mathcal A u^2)\,dA_g .
$$
函数 $1-\mathcal A u^2$ 的积分为零，但它不恒零：否则 $|u|$ 为正的常数，由连通性和连续性 $u$ 本身为常数，违背其零均值。令 $h=1-\mathcal A u^2$，可知该方向的一阶面积导数为零，而谱乘积导数严格为正。

若要求精确保持面积而不只是一阶面积导数为零，将 $g_t$ 再作常数缩放使其面积等于原面积。二维谱乘积在常数缩放下不变，因而这一具体方向仍证明不能在单重情形达到保角局部极大值。

</div>

<div data-mb-solution="ch62-ex02-answer" data-mb-for="ch62-ex02">

**练习 62.2 解。** 对 $x=e_3$，代入得 $G_{te_3}(x)=(1+t)e_3-t e_3=e_3$；对 $x=-e_3$，得到同一个南极。若 $x\cdot e_3=0$，则
$$
 G_{te_3}(x)=\frac{1-t^2}{1+t^2}x-\frac{2t}{1+t^2}e_3.
$$
因此赤道映至第三坐标恒为 $-2t/(1+t^2)$ 的纬线。该处球面长度倍率为 $(1-t^2)/(1+t^2)$，可由第 62.2 节的反演微分得到。当 $t=0$ 时为恒等映射；当 $t\uparrow1$ 时整个赤道趋于南极且倍率趋于零，但每个固定 $t<1$ 时仍为保角微分同胚。两个极点对所有参数均保持不动。

</div>

<div data-mb-solution="ch62-ex03-answer" data-mb-for="ch62-ex03">

**练习 62.3 解。** 对径映射下，$dA_g=e^{2\omega}dA_0$ 不变而每个坐标 $x_i$ 反号，故积分为零。能量在保角改变中不变，三个坐标能量之和为 $8\pi$，平方和为 $1$，把三个商的不等式相加即给 $\lambda_1\mathcal A\le8\pi$。如果取等，三个坐标都成为该 $g$ 的 Laplace 特征函数。按第 62.3 节的乘积法则，恒等映射到圆球的能量密度满足 $|d\mathrm{id}|^2=2e^{-2\omega}=\lambda_1$，迫使 $\omega$ 恒定。故在非恒定假设下严格。

</div>

<div data-mb-solution="ch62-ex04-answer" data-mb-for="ch62-ex04">

**练习 62.4 解。** $1+\epsilon P_2(x_3)$ 正且在对径映射下不变，故各坐标有零均值。标准球面平均下，$x_3$ 在 $[-1,1]$ 均匀分布（用高度和经度作面积坐标），因而
$$
 \mathbb E x_3^2=\tfrac13,\qquad
 \mathbb E x_3^4=\tfrac15,\qquad
 \mathbb E[x_3^2 P_2(x_3)]=\tfrac{2}{15}.
$$
同时 $\mathbb E P_2(x_3)=0$，绕轴旋转对称与 $\sum_i x_i^2=1$ 给 $\mathbb E[x_1^2 P_2(x_3)]=\mathbb E[x_2^2 P_2(x_3)]=-1/15$。所以总面积仍是 $4\pi$；保角不变性与圆球坐标的 Laplace 特征方程使每个坐标能量仍为 $8\pi/3$。对 $\epsilon>0$ 用 $x_3$ 得 $\lambda_1\le2/(1+2\epsilon/5)<2$；对 $\epsilon<0$ 用 $x_1$ 得 $\lambda_1\le2/(1-\epsilon/5)<2$。

</div>

<div data-mb-solution="ch62-ex05-answer" data-mb-for="ch62-ex05">

**练习 62.5 解。** $G_{te_3}$ 与绕轴旋转交换，故推前测度也旋转不变，平均向量的水平分量为零。写 $s=x_3$，直接化简第三分量为
$$
 (G_{te_3}(x))_3
   =\frac{(1+t^2)s-2t}{1+t^2-2ts}
   =\frac{s-v}{1-vs},\qquad v=\frac{2t}{1+t^2}.
$$
$v$ 随 $t\in(-1,1)$ 严格从 $-1$ 增到 $1$；分式对 $v$ 的导数为 $(s^2-1)/(1-vs)^2<0$（$-1<s<1$）。两极的测度为零，故积分对 $t$ 连续且严格递减。被积函数绝对值至多为 $1$，两端点态极限分别为 $1$ 和 $-1$（除去两极）；支配收敛给平均值的两端极限异号。于是恰有一个轴上参数使垂直分量也为零。

</div>

## 第六十三章

<div data-mb-solution="ch63-ex01-answer" data-mb-for="ch63-ex01">

**练习 63.1 解。** 在球面上排除 $\Psi$ 的临界值及 $\Psi$ 作用在 $\Phi$ 的临界值集合上所得的点。剩下任一 $y$ 有 $d$ 个不同的 $\Psi$ 原像，每一个都是 $\Phi$ 的正则值，各自又有 $e$ 个不同的原像。不同中间点对应的原像集合互不交，而且两层导数都非零，故 $y$ 是复合的正则值，正则原像数为 $ed$。由 (63.2) 得 $\lambda_1(g)\operatorname{Area}_g(M)\le8\pi ed$；若 $ed>1$ 则严格。

</div>

<div data-mb-solution="ch63-ex02-answer" data-mb-for="ch63-ex02">

**练习 63.2 解。** 紧连通性和最大模定理给 $\ell(0)=1$。在 Riemann–Roch 中取 $D=0$ 得 $1-\ell(K)=1-\gamma$，所以 $\ell(K)=\gamma=2$。再取 $D=K$，有 $\ell(K)-1=\deg K+1-\gamma$，推出 $\deg K=2\gamma-2=2$。$\ell(K)$ 是全纯一形式空间的维数。

若 $\omega_1,\omega_2$ 线性无关，亚纯函数 $f=\omega_1/\omega_2$ 非恒定，其极点只可能落在 $\omega_2$ 的零点，且总极点阶数不超过 $\deg K=2$。所以映射次数不超过 $2$；次数一将使曲面为球面，和亏格二矛盾，故恰为 $2$。应用 (63.2) 得 $\lambda_1\mathcal A<16\pi$。

即使两条一形式具有公共零点，商的极点只会因约分减少，不会增加；因此总极点阶数上界仍为二，无需事先证明典范线性系无基点。

</div>

<div data-mb-solution="ch63-ex03-answer" data-mb-for="ch63-ex03">

**练习 63.3 解。** 在有限复平面上，复导数的面积换元因子是 $d^2|z|^{2d-2}$，故用极坐标并令 $s=r^{2d}$，得到
$$
 \int F^*dA_0
 =8\pi d^2\int_0^\infty\frac{r^{2d-1}\,dr}{(1+r^{2d})^2}
 =4\pi d\int_0^\infty\frac{ds}{(1+s)^2}=4\pi d .
$$
无穷远单点不影响积分。若 $d>1$，则 $z=0$ 为临界点；再作球面保角平衡也保留该临界点，但取等要求 $|dF|^2=\lambda_1>0$ 处处成立，矛盾。圆球的 $\lambda_1\mathcal A=8\pi$，严格小于 $8\pi d$。

</div>

<div data-mb-solution="ch63-ex04-answer" data-mb-for="ch63-ex04">

**练习 63.4 解。** 周期坐标 $x\sim x+a,\ y\sim y+b$ 中，函数 $\exp(2\pi i(mx/a+ny/b))$ 对 $-\Delta$ 的特征值是 $4\pi^2(m^2/a^2+n^2/b^2)$，其中 $m,n$ 为整数。这些 Fourier 模式完备，最小的非零值为 $4\pi^2/\max(a,b)^2$，由较长边的一次频率给出。面积为 $ab$，所以
$$
 \lambda_1\mathcal A=4\pi^2\,\frac{\min(a,b)}{\max(a,b)}
              \le4\pi^2<16\pi.
$$
第一个不等式恰在 $a=b$ 时取等，因此方形在这族矩形环面中最好，但没有达到亏格一的次数二上界。

</div>

<div data-mb-solution="ch63-ex05-answer" data-mb-for="ch63-ex05">

**练习 63.5 解。** 对 $N$ 用第 63.3 节的 Riemann–Roch 预算，构造到球面次数 $d\le\eta+1$ 的全纯映射。复合后从 $M$ 出发的次数为 $ed$，所以
$$
 \lambda_1(g)\mathcal A\le8\pi e(\eta+1).
$$
要比较的是这条简明上界和 (63.3) 的数值：条件为 $e(\eta+1)<\gamma+1$。由题给等式 $\gamma+1=e(\eta-1)+R/2+2$，该条件等价于 $R>4(e-1)$。若等于这个阈值，两条数值上界相同；若低于阈值，仍可能通过选取 $N$ 上次数低于 $\eta+1$ 的映射进一步改进，但不能只从这条预算判定。

</div>

## 第六十四章

<div data-mb-solution="ch64-ex01-answer" data-mb-for="ch64-ex01">

**练习 64.1 解。** 对坐标逐个分部积分并相加，
$$
 m\,\operatorname{Vol}_g(M)=\int_M|dF|^2\,dV_g
       =-\int_M\langle F,\Delta_g F\rangle\,dV_g
       =\lambda\int_M|F|^2\,dV_g .
$$
左端严格为正，若 $\lambda\le0$ 则右端非正，矛盾。非紧的 Euclidean 例子是标准等距嵌入 $\mathbb R^m\to\mathbb R^{m+1}$，$x\mapsto(x,0)$。各坐标都是线性函数，所以 $\Delta F=0$。此时不能套用紧无边界的积分论证。

</div>

<div data-mb-solution="ch64-ex02-answer" data-mb-for="ch64-ex02">

**练习 64.2 解。** 令 $m=p+q$。积浸入落在半径 $R$ 的球面上要求 $r^2+s^2=R^2$。极小时由 (64.2) 坐标共同特征值为 $m/R^2$；而两块坐标由乘积 Laplace 算给 $p/r^2,q/s^2$，所以条件恰为
$$
 r^2=\frac{pR^2}{m},\qquad s^2=\frac{qR^2}{m}.
$$
反过来这些式子让共同值为 $m/R^2$，Takahashi 判据给极小性。球谐谱中两个因子的第一正值分别为 $p/r^2,q/s^2$，乘积谱是因子谱的两两和，含一因子常数的模式可取到二者的最小值。故此极小积的首个正值也是 $m/R^2$。

</div>

<div data-mb-solution="ch64-ex03-answer" data-mb-for="ch64-ex03">

**练习 64.3 解。** 对 $u,v$ 求导，两个切向量分别只在第一对和第二对坐标中非零，长度平方为 $k^2/2$、$1/2$。故诱导度量为 $g=(k^2/2)du^2+(1/2)dv^2$，$\Delta_g=(2/k^2)\partial_u^2+2\partial_v^2$。所以 $\Delta_gF=-2F$；共同值为 $2$，等于 $m/R^2$，这个浸入为极小。

然而一般环面 Fourier 模式 $\exp(i(lu+jv))$ 对 $-\Delta_g$ 的特征值为 $2l^2/k^2+2j^2$，其中 $l,j$ 为整数。首个正值由 $l=\pm1,j=0$ 给出，为 $2/k^2<2$。该浸入在 $u$ 方向具有 $k$ 重覆盖，坐标函数仅含频率 $k$，不包含定义域上的更低频率模式。

</div>

<div data-mb-solution="ch64-ex04-answer" data-mb-for="ch64-ex04">

**练习 64.4 解。** 对 $g=du^2+dv^2$，有 $\Delta_g(\cos u,\sin u)=-(\cos u,\sin u)$，且 $|dU|^2=|\partial_uU|^2+|\partial_vU|^2=1+0=1$。由 (64.3)，$U$ 是到单位圆的调和映射。其拉回度量为 $du^2$，在 $\partial_v$ 方向退化而在 $\partial_u$ 方向非零，不可能是 $du^2+dv^2$ 的单一倍率；而且秩恒为一，不是浸入。

</div>

<div data-mb-solution="ch64-ex05-answer" data-mb-for="ch64-ex05">

**练习 64.5 解。** $P=xx^{\mathsf T}$ 满足 $P^2=P$、$\operatorname{tr}P=1$，所以
$$
 |F|^2=\tfrac32\operatorname{tr}(P-I/3)^2
      =\tfrac32(1-2/3+1/3)=1 .
$$
对切向量 $v\perp x$，$dF_x(v)=\sqrt{3/2}(vx^{\mathsf T}+xv^{\mathsf T})$，用 Frobenius 内积可得 $|dF_x(v)|^2=3|v|^2$。极化说明 $F$ 的拉回度量是 $3g_0$，故相对于这份度量为等距浸入。各矩阵元正比于限制到球上的齐次调和二次多项式 $x_i x_j-\delta_{ij}|x|^2/3$（在 $\mathbb R^3$ 中两项的 Laplace 分别为 $2\delta_{ij}$ 和 $2\delta_{ij}$）。在 $g_0$ 下特征值是 $2(2+1)=6$，缩放到 $3g_0$ 下变为 $2$。Takahashi 判据于是给出到目标单位球的极小性。$F(-x)=F(x)$，所以它不是单射；实际上相等的矩阵 $xx^{\mathsf T}$ 决定同一条无向直线，只有这一对点相同。

此处等距浸入所用的定义域度量为诱导的 $3g_0$，并非原先的 $g_0$；在原度量下该映射是具有常数正伸缩的保角浸入。

</div>

## 第六十五章

<div data-mb-solution="ch65-ex01-answer" data-mb-for="ch65-ex01">

**练习 65.1 解。** 写正交基向量 $\boldsymbol u=(u_1,\ldots,u_m)^{\mathsf T}$，任一另选基可写成 $O\boldsymbol u$，其中 $OO^{\mathsf T}=I$。公式 (65.1) 的第一项为标量矩阵，第二项由积分 $\int h\boldsymbol u\boldsymbol u^{\mathsf T}\,dA_g$ 给出，故新矩阵是 $O D(h) O^{\mathsf T}$。若 $h=c$ 为常数，积分中 $\int h u_i u_j=c\delta_{ij}$、$\int h=c\mathcal A$，得 $D(h)=0$。精确度量是 $e^{2tc}g$，谱值乘 $e^{-2tc}$，面积乘 $e^{2tc}$，所以 $\Lambda$ 本来就完全不变。

</div>

<div data-mb-solution="ch65-ex02-answer" data-mb-for="ch65-ex02">

**练习 65.2 解。** 令 $\theta=2\pi x/a$，$\mathcal A=ab$，取 $u_1=\sqrt{2/\mathcal A}\cos\theta$、$u_2=\sqrt{2/\mathcal A}\sin\theta$。$h=\cos2\theta$ 有均值零。对角积分由倍角公式得 $\int h u_1^2\,dA_g=1/2$、$\int h u_2^2\,dA_g=-1/2$，交叉积分为零，因为 $\sin2\theta$ 与 $\cos2\theta$ 正交。因此 $D(h)=\operatorname{diag}(-\lambda\mathcal A,\lambda\mathcal A)$。右斜率为 $-\lambda\mathcal A$，左斜率为 $\lambda\mathcal A$，两侧合起来写成
$$
 \Lambda(g_t)=\Lambda(g)-\lambda\mathcal A\,|t|+o(|t|),
$$
所以这个方向上任一侧的小非零变形都降低谱量。

</div>

<div data-mb-solution="ch65-ex03-answer" data-mb-for="ch65-ex03">

**练习 65.3 解。** 若 $B$ 秩为 $1$ 且迹为一，则 $c=\mathcal A^{-1}=\boldsymbol u^{\mathsf T}B\boldsymbol u$ 是某个实归一首特征函数 $v$ 的平方。这使 $v$ 的绝对值为正的常数；连通性使其符号不能变化，故 $v$ 是非零常数，与正特征值矛盾。若 $B$ 秩为 $2$，谱分解得到的 $f_i$ 只有两个非零坐标，所以球面映射实际落在一个圆上，微分秩至多一。对于边长 $a>b$ 的矩形平坦环面，归一基为上题的 $u_1,u_2$，取 $B=I_2/2$ 得 $(u_1^2+u_2^2)/2=1/\mathcal A$；构造出来正是第 65.3 节的圆值映射。

秩二的半正定矩阵在谱分解后仅有两个正权系数，故非零坐标所张成的是二维线性目标子空间，与单位球相交为一维圆；曲面微分秩不能为二。

</div>

<div data-mb-solution="ch65-ex04-answer" data-mb-for="ch65-ex04">

**练习 65.4 解。** 取 $\int u^2\,dA_g=1$ 的实首特征函数 $u$，令 $h=\mathcal A u^2-1$，则 $h$ 光滑且积分为零。它不恒为零，否则 $u$ 的平方为正的常数，由连通性得 $u$ 常值，与特征值为正矛盾。由 (65.2)，
$$
 Q_h(u)=2\lambda\mathcal A\int_M
        (\mathcal A u^2-1)(\mathcal A^{-1}-u^2)\,dA_g
       =-2\lambda\int_M h^2\,dA_g<0 .
$$
由于 $\Lambda$ 的右导数为这些二次型值的最小值，故严格为负。由此知任意充分小的保角邻域均存在使 $\Lambda$ 减小的度量，因而不能有局部极小。若要求严格保持面积，再将变形度量作常数缩放，不改变 $\Lambda$。

</div>

<div data-mb-solution="ch65-ex05-answer" data-mb-for="ch65-ex05">

**练习 65.5 解。** 此处 $\mathcal A=4\pi$、$\lambda=2$，归一基为 $u_i=\sqrt{3/\mathcal A}\,x_i$。练习 62.4 给出 $\int h\,dA_0=0$、$\int h u_3^2\,dA_0=2/5$、$\int h u_1^2\,dA_0=\int h u_2^2\,dA_0=-1/5$。交叉项由反射对称性为零。因此 $D(h)$ 的特征值为 $-32\pi/5$ 和二重的 $16\pi/5$。较小值 $-32\pi/5$ 为 $\Lambda$ 的右导数，较大值 $16\pi/5$ 为左导数。二者异号，与圆度量的全局极大性一致，并表明极大值不要求具有相同的左右导数。

</div>

## 第六十六章

<div data-mb-solution="ch66-ex01-answer" data-mb-for="ch66-ex01">

**练习 66.1 解。** 平面内的球体浸入为仿射线性，平均曲率为零；其边缘的外法向沿径向，故满足 (66.1)。相对于该平面的一组正交坐标，$x_1,\ldots,x_m$ 为线性无关的调和函数，边界上 $\partial_\nu x_i=x_i/R$。其余环境坐标在适当旋转后恒为零，所以坐标张成空间的维数为 $m$。由第五十四章，球体谱为 $\ell/R$，$\ell=0,1,\ldots$，首个正值对应一次球谐，恰由这 $m$ 个坐标张成。

</div>

<div data-mb-solution="ch66-ex02-answer" data-mb-for="ch66-ex02">

**练习 66.2 解。** 由 $\Delta_gF=0$、$|dF|^2=m$ 及 (66.1)，
$$
 \Delta_g|F|^2=2m,\qquad
 \partial_\nu|F|^2=2\langle F,\partial_\nu F\rangle=2R .
$$
对第一式积分，应用 Green 公式与第二式，得 $2m\operatorname{Vol}_g(M)=2R\operatorname{Area}_g(\Sigma)$。另外
$$
 u=\frac{R^2-|F|^2}{2m}
$$
满足 $\Delta_g u=-1$ 且在边界为零。两个这样的函数之差是零迹调和函数，故由唯一性它就是扭转函数。

</div>

<div data-mb-solution="ch66-ex03-answer" data-mb-for="ch66-ex03">

**练习 66.3 解。** 由等距性和调和性，$\Delta_g|F|^2=2m>0$。若在内点取得局部最大值，则 Hessian 半负定、Laplace 不可能为正。故紧流形 $M$ 上的全局最大值只能在边界达到，且等于 $R^2$。任一内点均不能取到 $R^2$，所以内部位于开球中。边界上由等距性得 $|dF(\nu)|=1$，共同边界方程给出 $\sigma R=1$，从而 $dF(\nu)=F/R$。再由 (64.1) 中的 $\Delta_g F=m H^{\mathbb R}$ 得极小性。

</div>

<div data-mb-solution="ch66-ex04-answer" data-mb-for="ch66-ex04">

**练习 66.4 解。** 新度量为 $g'=s^2g$，外单位法向 $\nu'=s^{-1}\nu$，所以 $d(sF)(\nu')=dF(\nu)=F/R=(sF)/(sR)$，仍满足自由边界。Laplace 乘 $s^{-2}$，故新位置向量仍调和，极小性保留。坐标对应的 Steklov 值变为 $1/(sR)$，与练习 54.1 的总体缩放律一致。体积变为 $s^m\operatorname{Vol}_g(M)$，边界面积变为 $s^{m-1}\operatorname{Area}_g(\Sigma)$，因此 (66.4) 的两边均乘 $s^m$。

</div>

<div data-mb-solution="ch66-ex05-answer" data-mb-for="ch66-ex05">

**练习 66.5 解。** 对一对坐标用 Green 公式，$\int_M\langle\nabla F_i,\nabla F_j\rangle\,dV_g=\int_\Sigma F_i\,\partial_\nu F_j\,dS_g$，因为 $\Delta_g F_j=0$。由 $\partial_\nu F_j=F_j/R$ 即得矩阵恒等式。它还说明，这些坐标任一线性组合的内部能量正是其边界范数平方乘 $1/R$。这 $d$ 维边界空间都满足零均值（见 (66.4)），与常数正交。加入常数，得到一个 $d+1$ 维的试探空间：分子不变而分母只会增加，因此所有非零向量的 Rayleigh 商至多为 $1/R$。由 (54.3) 得 $\sigma_d\le1/R$，亦即不超过该共同值的正谱值按重数至少有 $d$ 个。

若 $m=1$，使用本章阐明的有限谱情形：边界为两点且零均值空间维数为一，$d=1$，故同一极小极大论证在有限维边值空间中仍成立。

</div>

## 第六十七章

<div data-mb-solution="ch67-ex01-answer" data-mb-for="ch67-ex01">

**练习 67.1 解。** 因 $\tanh1<1$，有 $1\cdot\tanh1<1$；而 $e^3>5$ 给 $\tanh(3/2)=(e^3-1)/(e^3+1)>2/3$，故 $(3/2)\tanh(3/2)>1$。由严格单调，$1<T_*<3/2$。上端面半径为 $c\cosh T_*=1/T_*$，高度为 $cT_*=1/\cosh T_*$。二者的平方之和为 $\tanh^2 T_*+\operatorname{sech}^2 T_*=1$，所以它落在单位球面上。

</div>

<div data-mb-solution="ch67-ex02-answer" data-mb-for="ch67-ex02">

**练习 67.2 解。** 取 $T=T_*$，诱导面积元是 $c^2\cosh^2s\,ds\,d\theta$，故
$$
 \operatorname{Area}(M)=2\pi c^2\left(T+\tfrac12\sinh(2T)\right).
$$
由 $\tanh T=1/T$，有 $\sinh T\cosh T=\cosh^2T/T$；再用 $c=1/(T\cosh T)$，可将括号乘 $c^2$ 化为 $1/(T\cosh^2T)+1/T^3=1/T$。故面积为 $2\pi/T$。两个边界圆各长 $2\pi/T$，而 (66.4) 对 $m=2,R=1$ 说面积是边界总长的一半，得同样结果。

此面积积分按定义域上的诱导面积元计算；在后续多重覆盖情形中，面积应计覆盖重数而不能仅取像的面积。

</div>

<div data-mb-solution="ch67-ex03-answer" data-mb-for="ch67-ex03">

**练习 67.3 解。** $k$ 重参数化不改变局部的自由边界极小性；其诱导度量是 $c^2\cosh^2s\,(ds^2+k^2d\theta^2)$。因此保角模型为平圆筒，圆周半径 $k$、长度 $2T_*$，两端相对于平圆筒的密度都是 $p=1/T_*$。零频率正根仍是 $1/(T_*p)=1$；一次角频率是 $1/k$，同号端面模式给
$$
 \frac{1}{kp}\tanh(T_*/k)=\frac{T_*}{k}\tanh(T_*/k)<1,
$$
由于 $x\tanh x$ 严格递增且 $T_*\tanh T_*=1$，故上述值严格小于一。所有更高频率的同号端面模式严格更大，同频反号模式也严格更大，因此该值为 $\sigma_1$，由 $\cos\theta,\sin\theta$ 对应重数二。环境坐标的角向模式则为 $\cos(k\theta),\sin(k\theta)$，其共同值仍为 $1$，不再对应 $\sigma_1$。

更明确地，第 $j$ 次角向频率为 $j/k$，同号谱值为 $\frac{j}{kp}\tanh(jT_*/k)$，关于正整数 $j$ 严格递增；反号谱值为同一频率乘相应 $\coth$ 而更大。所以 $k$ 重覆盖确产生比环境角向坐标 $j=k$ 更低的首正模式。

</div>

<div data-mb-solution="ch67-ex04-answer" data-mb-for="ch67-ex04">

**练习 67.4 解。** 诱导度量乘 $R^2$，全部 Steklov 值乘 $1/R$。由单位球里的首个正值重数三，按重数的前三个正值均为 $1/R$。边界长度变为 $4\pi R/T_*$，面积变为 $2\pi R^2/T_*$，所以 $\sigma_1|\partial M|=4\pi/T_*$ 与半径无关。面积关系也吻合 $2\operatorname{Area}(M)=R|\partial M|$。

</div>

<div data-mb-solution="ch67-ex05-answer" data-mb-for="ch67-ex05">

**练习 67.5 解。** 由 (67.4) 和 $|\partial M|=4\pi p$，谱乘积为 $4\pi\min\{1/T,\tanh T\}$。若 $T<T_*$，则 $T\tanh T<1$，故取严格递增的 $\tanh T$；若 $T>T_*$，则取严格递减的 $1/T$。在交点处的左导数为 $4\pi\operatorname{sech}^2T_*>0$，右导数为 $-4\pi/T_*^2<0$。这一计算基于 (67.1) 的特定一参数度量族及其可分离的谱。一般变形未必保留相同的角向结构及边界测度分配，因此只证明截取族内的极大性。

</div>

## 第六十八章

<div data-mb-solution="ch68-ex01-answer" data-mb-for="ch68-ex01">

**练习 68.1 解。** 若 $|x|=R$，则 $|F_t(x)|^2=(1-t^2a^2/R^2)R^2+t^2a^2=R^2$。对足够小 $t$，诱导度量是原 Euclidean 度量乘 $1-t^2a^2/R^2$。故面积为 $\operatorname{Vol}_g(M)(1-t^2a^2/R^2)^{m/2}$，二阶导数为 $-ma^2\operatorname{Vol}_g(M)/R^2$。初始速度 $V$ 是常数 $a$ 乘平面单位法向，$|A|=0$，所以 (68.2) 给 $Q(a,a)=-a^2\operatorname{Area}_g(\Sigma)/R$；用球体的边界面积关系 (66.4)，恰得同一结果。

若 $a=0$，变分恒定且两侧的二阶导数均为零；若 $a\ne0$，对 $|t|<R/|a|$ 诱导度量正定，内点的环境范数平方严格小于 $R^2$，故此变分实际留在闭球中。

</div>

<div data-mb-solution="ch68-ex02-answer" data-mb-for="ch68-ex02">

**练习 68.2 解。** 取 $i$ 轴与最后一条法向坐标轴组成的旋转平面，可令原坐标 $(x_i,0)$ 变为 $(x_i\cos t,x_i\sin t)$，其他坐标不变。初始法向速度为 $u=x_i$，旋转保持面积及外球壁，故面积二阶导数是零。另一方面，$\Delta x_i=0$ 且 $\partial_\nu x_i=x_i/R$，由 Green 公式，
$$
 Q(x_i,x_i)=\int_M|\nabla x_i|^2\,dV_g-R^{-1}\int_\Sigma x_i^2\,dS_g=0.
$$
同一分部积分等式以任意光滑函数为第二个配对变量均成立且值为零，故坐标速度属于双线性型的核，而非仅满足其自身的二次型为零。

</div>

<div data-mb-solution="ch68-ex03-answer" data-mb-for="ch68-ex03">

**练习 68.3 解。** 新诱导度量为 $s^2g$，因而梯度平方及主曲率平方都乘 $s^{-2}$（新形算子的主曲率为原来的 $1/s$）。体积乘 $s^m$、边界面积乘 $s^{m-1}$，半径倒数乘 $s^{-1}$。故对不变的标量函数 $u$，
$$
 Q_{\mathrm{new}}(u,u)=s^{m-2}Q(u,u).
$$
倍数为正，指标与零度均保持。若速度随长度改为 $su$，二次型再乘 $s^2$，总因子变为 $s^m$；这也与实际面积沿缩放变分乘 $s^m$ 一致。

</div>

<div data-mb-solution="ch68-ex04-answer" data-mb-for="ch68-ex04">

**练习 68.4 解。** 由 (68.3) 的变分刻画，最低值 $\mu_1\le Q(1,1)/\|1\|_2^2$。代入 (68.2) 得
$$
 \mu_1\le-\frac{\int_M |A|^2\,dV_g}{\operatorname{Vol}_g(M)}
          -\frac{\operatorname{Area}_g(\Sigma)}{R\operatorname{Vol}_g(M)}.
$$
自由边界极小浸入满足 $R\operatorname{Area}_g(\Sigma)=m\operatorname{Vol}_g(M)$，故第二项为 $-m/R^2$。这给出了严格负的显式上界；不需要断言常数是实际最低特征函数。

</div>

<div data-mb-solution="ch68-ex05-answer" data-mb-for="ch68-ex05">

**练习 68.5 解。** 取所有 $\sigma_j<1/R$ 的边界谱函数的调和延拓张成空间，维数等于这些编号个数，因为迹在这个空间上是单射。对任意非零组合 $U_z$，其中 $z=\sum_j c_j z_j$，边界谱基正交规范使
$$
 \int_M|\nabla U_z|^2\,dV_g-R^{-1}\int_\Sigma z^2\,dS_g
                 =\sum_j(\sigma_j-1/R)c_j^2<0 .
$$
再扣去非负项 $\int_M |A|^2 U_z^2\,dV_g$ 只会让 $Q(U_z,U_z)$ 更小。因此这整个空间是 $Q$ 的负定子空间，得所需下界。这是利用 Steklov 试探空间估计 Jacobi 变分形式，并不是把这些函数误当成同时满足 (68.3) 的本征函数。

由于 Steklov 谱离散且趋于无穷，低于 $1/R$ 的编号数有限，所构造的试探空间因而确为有限维负定子空间。

</div>

## 第六十九章

<div data-mb-solution="ch69-ex01-answer" data-mb-for="ch69-ex01">

**练习 69.1 解。** 由 Euclidean 环境的 Gauss 方程，曲面的内在 Gauss 曲率为两主曲率之积，即 $K=-1/(c^2\cosh^4s)$。面积元为 $c^2\cosh^2s\,ds\,d\theta$，于是
$$
 \int_M K\,dA_g=-2\pi\int_{-T}^T\operatorname{sech}^2s\,ds
              =-4\pi\tanh T=-4\pi/T .
$$
该总内在曲率积分中尺度因子 $c$ 完全抵消，符合二维总曲率在常数度量缩放下的不变性。

</div>

<div data-mb-solution="ch69-ex02-answer" data-mb-for="ch69-ex02">

**练习 69.2 解。** $v=\cosh s$ 的边界系数分别为 $v'(0)/v(0)=0$、$v'(T)/v(T)=p$，故 (69.3) 的边界贡献恰由 (69.2) 的 Robin 项抵消。中间项的系数为 $j^2-1-2\operatorname{sech}^2s=(j^2-3)+2\tanh^2s$。因此
$$
 b_j(y)=\int_0^T\cosh^2s\,[(y/\cosh s)']^2\,ds
       +(j^2-3)\int_0^T y^2\,ds
       +2\int_0^T\tanh^2s\,y^2\,ds .
$$
最后一项对非零 $H^1$ 函数严格为正，因为 $\tanh^2s$ 只在单点 $0$ 为零。所以所求界为严格不等式（对任意非零函数）。

</div>

<div data-mb-solution="ch69-ex03-answer" data-mb-for="ch69-ex03">

**练习 69.3 解。** 绕 $e_1$ 的速度为 $(0,-cs,c\cosh s\sin\theta)$，与 $n$ 的内积为 $-c(s\operatorname{sech}s+\sinh s)\sin\theta=-c w(s)\sin\theta$。绕 $e_2$ 的速度为 $(cs,0,-c\cosh s\cos\theta)$，投影为 $c w(s)\cos\theta$。绕 $e_3$ 的速度为 $c(-\cosh s\sin\theta,\cosh s\cos\theta,0)$，内积恒零，因为它就在参数 $\theta$ 的方向上。前两个投影独立，并且第 69.3 节已经证明整个双线性核恰由这两个角模式构成，所以没有其他零方向被旋转计算遗漏。

</div>

<div data-mb-solution="ch69-ex04-answer" data-mb-for="ch69-ex04">

**练习 69.4 解。** 对 $u_0$，奇区间计算给 $b_0(\tanh s)=(1/T)(1-2/T^2)$。折回原区间乘 $2$，并且常数角函数的平方积分为 $2\pi$，所以
$$
 Q(u_0,u_0)=\frac{4\pi}{T}\left(1-\frac{2}{T^2}\right).
$$
对 $u_1$，偶区间计算给 $b_1(\operatorname{sech}s)=-2p\operatorname{sech}^2T$。折回乘 $2$，而角函数 $\cos\theta$ 的平方积分为 $\pi$（它的导数平方积分也为 $\pi$），故
$$
 Q(u_1,u_1)=-4\pi p\,\operatorname{sech}^2T
           =-\frac{4\pi}{T}(1-T^{-2}).
$$
两值严格为负；第一值用 $T<\sqrt2$，第二值用 $T>1$。

</div>

<div data-mb-solution="ch69-ex05-answer" data-mb-for="ch69-ex05">

**练习 69.5 解。** 两个端面固定，所有角系数半区间上都有 $y(T)=0$，因此 $b_0$ 的偶、奇块均由 (69.3) 非负。又因 $b_j(y)=b_0(y)+j^2\int_0^T y^2\,ds$，当 $j\ge1$ 时这个受限形式在非零函数上严格为正。故整个固定边界形式非负。

在 $j=0$ 的偶块中，零能解 $1-s\tanh s$ 满足端点为零，并使 (69.3) 的第一项恰为零；全部取零的函数均为它的倍数。奇块使用正解 $v=\tanh s$，若取零，则 $y$ 为 $v$ 的倍数；再由 $y(T)=0$ 且 $v(T)>0$，得到该函数为零。受限形式非负时，$Q(u,u)=0$ 等价于 $u$ 属于双线性型的核：取任意 $v$，将 $Q(u+tv,u+tv)\ge0$ 对正负小 $t$ 展开，得交叉项为零。因此固定边界的指标为零、零度为一，核由 $1-s\tanh s$ 张成。固定边界与自由边界的指标、零度不同，源于两种变分空间及边界条件的不同。

固定边界的零度这里指在零迹空间上限制后的双线性型的核维数，而非原自由边界双线性核与该空间的交集。两者的自然末端边界条件不同。

</div>

## 第七十章

<div data-mb-solution="ch70-ex01-answer" data-mb-for="ch70-ex01">

**练习 70.1 解。** Codazzi 使 $(\nabla A)(X,Y,Z)$ 关于三项对称，在一点的正交规范标架中便有 $\sum_i\nabla_i A_{ij}=\sum_i\nabla_j A_{ii}$，右侧正是 $\operatorname{tr}_g A$ 的导数。对 $B$，构造向量场 $Z=\sum_i\langle\nabla_{e_i}B,B\rangle e_i$（表达不依赖标架）。用度量相容性求散度，
$$
 \operatorname{div}Z=\langle\Delta B,B\rangle+|\nabla B|^2.
$$
闭流形上积分散度为零，即得分部积分式。取 $B=A$，再代入 $\Delta A=(m\kappa-S)A$，得到 $-\int|\nabla A|^2=\int(m\kappa-S)S$，与 (70.4) 完全一致。

</div>

<div data-mb-solution="ch70-ex02-answer" data-mb-for="ch70-ex02">

**练习 70.2 解。** 长度乘 $s$ 后，诱导度量乘 $s^2$，球面曲率 $\kappa$ 乘 $s^{-2}$。标量第二基本形式作为二阶协变张量乘 $s$（法向仍为原单位向量），形算子则乘 $s^{-1}$；故 $S$ 乘 $s^{-2}$。常数度量缩放不改变 Levi-Civita 联络，所以 $\nabla A$ 的协变三阶分量也乘 $s$，用三个逆度量取范数平方得到倍率 $s^2s^{-6}=s^{-4}$。对普通函数，Laplace 乘 $s^{-2}$，新的 $S$ 又乘 $s^{-2}$，故 $\Delta S$ 乘 $s^{-4}$。最后 $\kappa S,S^2$ 均乘 $s^{-4}$，正好匹配恒等式中的其他项。

</div>

<div data-mb-solution="ch70-ex03-answer" data-mb-for="ch70-ex03">

**练习 70.3 解。** 写环境位置为 $(x,y)$，其中 $|x|=r,|y|=s$。可取单位法向
$$
 n=\left(\frac{s}{rR}x,-\frac{r}{sR}y\right).
$$
它的范数为一、与位置及切空间正交。沿第一因子求导，$-D n$ 的系数为 $-s/(rR)$，沿第二因子为 $r/(sR)$。极小条件为 $-ps/r+qr/s=0$，即 $ps^2=qr^2$。结合 $r^2+s^2=R^2$ 得 $r^2=pR^2/m,s^2=qR^2/m$。此时两主曲率平方分别为 $q/(pR^2)$ 和 $p/(qR^2)$，故 $S=p\,q/(pR^2)+q\,p/(qR^2)=m/R^2=m\kappa$。

</div>

<div data-mb-solution="ch70-ex04-answer" data-mb-for="ch70-ex04">

**练习 70.4 解。** 因 $S$ 非负且不恒零，$\int S>0$。写 $S_{\max}=\max_M S$，(70.4) 给
$$
 0\le\int|\nabla A|^2=\int S(S-m\kappa)
              \le (S_{\max}-m\kappa)\int S .
$$
两边除以 $\int S>0$ 得 $S_{\max}\ge m\kappa$，中间保留的不等式就是所需梯度估计。若 $S$ 恒为 $s_0>0$，(70.3) 左边为零，故逐点 $|\nabla A|^2=s_0(s_0-m\kappa)$；可见若此常值小于阈值就会与非负性矛盾。

尤其当 $S_{\max}=m\kappa$ 时，梯度积分为零，故形算子平行，且 $S$ 为正的常数。该结论正好与下一章夹逼的非零分支衔接。

</div>

<div data-mb-solution="ch70-ex05-answer" data-mb-for="ch70-ex05">

**练习 70.5 解。** 逐方向求 $S$ 的导数，$\partial_i S=2\langle\nabla_i A,A\rangle$，由 Cauchy–Schwarz 后求和得 $|\nabla S|^2\le4S|\nabla A|^2$。链式法则给
$$
 \begin{aligned}
 \Delta f_\epsilon
 &=\frac{\tfrac12\Delta S}{f_\epsilon}-\frac{|\nabla S|^2}{4f_\epsilon^3}\\
 &\ge\frac{(m\kappa-S)S}{f_\epsilon}
       +\frac{|\nabla A|^2}{f_\epsilon}
           \left(1-\frac{S}{S+\epsilon^2}\right)
 \ge\frac{(m\kappa-S)S}{f_\epsilon}.
 \end{aligned}
$$
在 $S>0$ 的开集上，$\sqrt S$ 光滑，直接链式法则或取 $\epsilon\downarrow0$（在每个远离零集的小邻域上有二阶光滑收敛）得到 $\Delta\sqrt S\ge(m\kappa-S)\sqrt S$。使用 $f_\epsilon$ 可避免在零点对未必光滑的张量范数求二阶导数，也避免了分母为零。

</div>

## 第七十一章

<div data-mb-solution="ch71-ex01-answer" data-mb-for="ch71-ex01">

**练习 71.1 解。** 沿单位主向量 $e_i$，Gauss 方程给 Ricci 值
$$
 \sum_{j\ne i}(\kappa+\lambda_i\lambda_j)
       =(m-1)\kappa-\lambda_i^2
$$
（用极小条件 $\sum_j\lambda_j=0$）。主方向标架中的非对角 Ricci 成分为零，取迹得标量曲率 $m(m-1)\kappa-S$。在乘积模型中，$\lambda$ 分布的 Ricci 值是 $[(m-1)-q/p]\kappa=[m(p-1)/p]\kappa$，另一个分布则为 $[m(q-1)/q]\kappa$。所以 Ricci 正定恰在 $p,q\ge2$，而任一混合平面截面曲率 $\kappa+\lambda\mu=0$，总没有处处严格正截面曲率。

</div>

<div data-mb-solution="ch71-ex02-answer" data-mb-for="ch71-ex02">

**练习 71.2 解。** 若夹逼定理进入非零平行分支，在每一点都有两个正维主分布，取两个分布各一个单位向量便构造出混合截面，其截面曲率为零。这和某一点所有截面严格为正已经矛盾。因此只能进入 $S=0$ 的大球分支；其他点不需要另加严格正条件。反过来，大球的截面曲率恰为常数 $\kappa>0$。

</div>

<div data-mb-solution="ch71-ex03-answer" data-mb-for="ch71-ex03">

**练习 71.3 解。** 由 (70.4) 及积分假设，$\int_M|\nabla A|^2\le0$，故 $\nabla A=0$ 处处成立。因此 $S$ 为常数 $s_0\ge0$；代入 (70.3)，左端为零，故 $s_0(m\kappa-s_0)=0$，即 $s_0=0$ 或 $m\kappa$。后续分类仅使用形算子平行及这两个常数取值，因此得到同样的两类全局像与覆盖结论。此积分假设并未预设逐点上界；逐点结论由方程推出。

</div>

<div data-mb-solution="ch71-ex04-answer" data-mb-for="ch71-ex04">

**练习 71.4 解。** 定理给到标准乘积的有限局部等距覆盖；设层数为 $d$。在每个被均匀覆盖的小坐标邻域上有 $d$ 份等距逆像，用单位分解求和给总体积为 $d$ 倍标准乘积体积。若 $p=q=1$，两个半径均为 $R/\sqrt2$。将第一个圆周坐标 $u$ 改为 $ku$（整数 $k\ge1$），保持两个坐标各有周期 $2\pi$，则新的诱导度量为 $(R^2/2)(k^2du^2+dv^2)$，是到原环面的 $k$ 层等距覆盖，体积是原来的 $k$ 倍。但局部度量及形算子由覆盖拉回，因而 $S=2/R^2$ 不变。$k>1$ 时这个浸入不是单射。

</div>

<div data-mb-solution="ch71-ex05-answer" data-mb-for="ch71-ex05">

**练习 71.5 解。** 构造 $\widetilde M$ 为在 $M$ 每点选择沿浸入的球面内单位法向的空间，局部由两份法向选择组成，过渡为恒等或交换，故是光滑二重覆盖。拉回度量并复合原浸入得到双侧浸入，紧性保持；任取一个连通分支，它仍覆盖整个 $M$（像开闭），满足相同的极小性与 $S$ 夹逼。应用定理，像必为某个大球或某个 Clifford 球面乘积。

大球在环境球面中的法向可由其恒定的 Euclidean 单位法向给出；乘积也有全局定义的单位法向，例如练习 70.3 中的 $(s x/(rR),-r y/(sR))$。因为原浸入和二重覆盖后的浸入具有完全相同的像，且原浸入的微分维数等于这个光滑子流形的维数，原浸入各点的球面内法线正是该像的法线。把上述全局单位法向沿原浸入回拉，便得到原超曲面的全局单位法向，它实际上是双侧的。

若初始单位法向二重覆盖不连通，选任一连通分支仍覆盖全部连通底流形；若连通，则直接应用夹逼定理。两种情况下均能由像的全局法向得到原浸入的全局法向，不需要假定原浸入单射。

</div>

## 第七十二章

<div data-mb-solution="ch72-ex01-answer" data-mb-for="ch72-ex01">

**练习 72.1 解。** 取 $T_{111}=m-1$，取 $T_{ii1}=T_{i1i}=T_{1ii}=-1$（$2\le i\le m$），其余全零。它显然全对称；当 $k=1$，$\sum_i T_{ii1}=m-1-(m-1)=0$，当 $k\ne1$，各 $T_{iik}$ 为零，所以各次迹都为零。又 $|A|^2=(m-1)^2+(m-1)=m(m-1)$；按范数导数的代数表达式，只有 $k=1$ 的分量非零，平方为 $|A|^2$。而
$$
 |T|^2=(m-1)^2+3(m-1)=(m-1)(m+2).
$$
两者之比为 $(m+2)/m=1+2/m$，故这组代数数据在 (72.1) 的系数上取等。这个构造只断言在所用代数条件下系数锐，并不需要声称任意这样的点态数据都在某个指定超曲面上实现。

</div>

<div data-mb-solution="ch72-ex02-answer" data-mb-for="ch72-ex02">

**练习 72.2 解。** $0\le a_\epsilon-a\le\epsilon$，故在相对紧域上一致收敛，也强 $L^2$ 收敛。在 $a>0$ 处，$\nabla a_\epsilon=(a/a_\epsilon)\nabla a$ 收敛到 $\nabla a$；在 $a=0$ 处，$\nabla S=0$，故对每个 $\epsilon$ 都有 $\nabla a_\epsilon=0$。又由普通 Cauchy–Schwarz，$|\nabla a_\epsilon|=|\langle\nabla A,A\rangle|/a_\epsilon\le|\nabla A|$。后者在紧集上有界且平方可积，所以支配收敛给梯度强 $L^2$ 收敛到上述逐点极限。弱导数定义在 $L^2$ 极限下封闭（对光滑紧支撑测试函数分部积分并取极限），所以该极限正是 $a$ 的弱梯度。这给 $H^1$ 收敛，且说明零集上的这一弱梯度代表为零。

</div>

<div data-mb-solution="ch72-ex03-answer" data-mb-for="ch72-ex03">

**练习 72.3 解。** 对 $g=c^2\cosh^2s\,(ds^2+d\theta^2)$，曲率范数为 $a=\sqrt2/(c\cosh^2s)$，所以 $\log a=\log(\sqrt2/c)-2\log\cosh s$。其平圆筒 Laplace 是 $-2\operatorname{sech}^2s$，而保角度量里的 Laplace 再除以 $c^2\cosh^2s$，得到
$$
 \Delta_g\log a=-2/(c^2\cosh^4s)=2K .
$$
最后一等式也可由主曲率之积直接得到。乘积 $\widehat g=a g=\sqrt2 c\,(ds^2+d\theta^2)$ 具有常系数，在其圆筒坐标中显然局部平坦。

</div>

<div data-mb-solution="ch72-ex04-answer" data-mb-for="ch72-ex04">

**练习 72.4 解。** 当 $a>0$ 处处成立时，$\log a$ 为闭曲面上的光滑函数。积分 (72.4) 并分部积分得 $2\int_M K\,dA_g=0$。由 Gauss–Bonnet 公式 $\int_M K\,dA_g=2\pi\chi(M)$，得到 $\chi(M)=0$。闭连通定向曲面满足 $\chi=2-2\gamma$，故亏格 $\gamma=1$。若 $a$ 存在零点，$\log a$ 不再是全局光滑函数，删去零点邻域后作分部积分将出现额外的边界项，故不能直接沿用上述闭曲面的积分论证。

此外，若环境曲率 $\kappa\le0$，则处处 $a>0$ 时 $K=\kappa-a^2/2<0$，与 $\int_M K\,dA_g=0$ 矛盾。因此该处处非零假设与闭曲面条件在非正曲率环境中不相容。

</div>

<div data-mb-solution="ch72-ex05-answer" data-mb-for="ch72-ex05">

**练习 72.5 解。** 取一点联络系数为零的正交规范标架。Weingarten 公式给 $D_{e_i}n=-\sum_j A_{ij}dF(e_j)$；再求导取迹。切向项是 $-\sum_j(\sum_i\nabla_i A_{ij})dF(e_j)$，由极小 Codazzi 散度为零；法向项由 Gauss 公式为 $-(\sum_{ij}A_{ij}^2)n=-|A|^2 n$，故 $\Delta_g n=-|A|^2n$。点乘常向量 $b$ 得 $\Delta_g w=-|A|^2w$。

对 $\zeta=\phi/w$，有 $\phi=w\zeta$，且因 $w>0$ 光滑，$\zeta$ 也紧支撑光滑。展开 $|\nabla(w\zeta)|^2$ 得
$$
 \int|\nabla\phi|^2=\int w^2|\nabla\zeta|^2+
       \int\langle\nabla w,\nabla(w\zeta^2)\rangle.
$$
末项分部积分后为 $-\int w\zeta^2\Delta w=\int|A|^2\phi^2$，故得所求恒等式与非负性。这给出了紧支撑法向变分的非负二次型判据。

此积分所用紧支撑在流形内部，因此没有边界通量项。若允许非零边界迹的变分（如自由边界超曲面），还需另分析相应边界条件及第二变分中的边界项，不能由此直接推出自由边界稳定性。

</div>

## 第七十三章

<div data-mb-solution="ch73-ex01-answer" data-mb-for="ch73-ex01">

**练习 73.1 解。** 若 $q=0$，(73.2) 为 $I\le B+2D+E$ 和 $I\ge(1+\alpha)B+2D$。比较即得 $\alpha B\le E$（交叉项恰消失）。再用 $|D|\le\sqrt{BE}$，
$$
 I\le(\sqrt B+\sqrt E)^2
        \le(1+\alpha^{-1/2})^2 E .
$$
由于 $\alpha=2/m$，常数可取 $(1+\sqrt{m/2})^2$，比正文适用于一般非零 $q$ 的 Young 不等式估计更简洁。

</div>

<div data-mb-solution="ch73-ex02-answer" data-mb-for="ch73-ex02">

**练习 73.2 解。** 用正文距离截断 $\eta_L$（在 $B_L$ 为一，支撑于闭 $B_{2L}$、梯度几乎处处不超过 $1/L$）。闭包紧保证它是紧支撑 Lipschitz 函数，不需要调用全局完备性。因此由 (73.3)，
$$
 \int_{B_L(x_0)} |A|^p\,dV_g
 \le C(m,q)L^{-p}\operatorname{Vol}(B_{2L}(x_0)).
$$
左端估计内球的曲率积分，而右端涉及截断函数梯度的支撑区域，并以两倍半径球的体积控制；缺少这一体积的控制时，不能再将右端估计为半径的幂函数。

因为梯度几乎处处仅支撑于过渡环带，还可将右端中的体积替换为 $\operatorname{Vol}(B_{2L}\setminus B_L)$；原式用整个外球体积作一个方便的上界，并不要求内球体积满足外加增长条件。

</div>

<div data-mb-solution="ch73-ex03-answer" data-mb-for="ch73-ex03">

**练习 73.3 解。** 要求 $m<4+2\sqrt{2/m}$ 且 $p\ge4$。当 $m\le3$ 直接取 $p=4$，$m=4$ 可取 $q=1/4$ 即 $p=9/2>4$；当 $m=5$ 可取 $q=3/5$，因 $q^2=9/25<2/5$，得到 $p=26/5>5$。若 $m\ge6$，上端 $4+2\sqrt{2/m}\le4+2/\sqrt3<6\le m$，不可能选到 $p>m$。因此这些整数维数恰为 $2,3,4,5$。这只判定这组吸收常数和截断估计可处理的范围，不是更高维稳定性分类。

</div>

<div data-mb-solution="ch73-ex04-answer" data-mb-for="ch73-ex04">

**练习 73.4 解。** 将上一题的截断估计取 $L=L_j$，右边沿这个序列趋零。对任一固定 $r$，当 $j$ 充分大有 $B_r(x_0)\subset B_{L_j}(x_0)$，故 $\int_{B_r}|A|^p=0$。由连通性、连续性与非负性，可知 $A=0$，再用完备及测地线的论证得到整个仿射平面。

若外部 Euclidean 球中的体积按参数域计数，即 $\operatorname{Vol}_g(F^{-1}(B_L^{\mathbb R^{m+1}}(F(x_0))))$，则内在距离不小于两像间的 Euclidean 距离（定义域路径的长度与其浸入像的路径长度相同）。因此内在球包含于上述原像，原像体积的上界也给出内在球的体积上界。对可能多重覆盖的浸入，这一比较必须按原像计重数，不能未经核验就使用像的面积。

</div>

<div data-mb-solution="ch73-ex05-answer" data-mb-for="ch73-ex05">

**练习 73.5 解。** 在整张图像上，向上的单位法向为 $n=(-Dh,1)/\sqrt{1+|Dh|^2}$。其最后一个分量严格为正，练习 72.5 的证书即给出 (73.1)。此外图像诱导的距离不小于底空间 Euclidean 距离，故图像上的 Cauchy 列投影到底空间有极限 $x$；在包含 $x$ 的小闭球里 $Dh$ 有界，所以把底空间直线提升到图像，长度至多是 Euclidean 长度的一个固定倍数。这使原 Cauchy 列收敛到 $(x,h(x))$，从而图像完备。

将 $n$ 沿竖直方向延拓成环境中的单位向量场 $N(x,z)=(-Dh(x),1)/\sqrt{1+|Dh(x)|^2}$。极小图像的垂直紧支撑变分使面积泛函 $\int\sqrt{1+|Dh|^2}$ 驻定，求导并分部积分得 $\operatorname{div}_x(Dh/\sqrt{1+|Dh|^2})=0$，故 $\operatorname{div}_{\mathbb R^{m+1}}N=0$。固定中心在图像上的点 $z_0$。对与图像横截的球面 $\partial B_L(z_0)$，考虑下图区 $z<h(x)$ 与球的交。它的边界由图像部分和球面部分组成，分界处为低一维的光滑交线。图像部分的外法向恰为 $N$，所以散度定理给
$$
 \operatorname{Area}_g(F^{-1}(B_L(z_0)))
 =-\int_{\partial B_L(z_0)\cap\{z<h(x)\}}\langle N,\nu_{\rm sphere}\rangle\,dS
 \le \operatorname{Area}(\partial B_L(z_0))
 =(m+1)\omega_{m+1}L^m .
$$
这里 $\omega_{m+1}$ 为单位 $(m+1)$ 维球体积。可先选正则半径：图像上的平方距离函数光滑，Sard 定理保证其正的正则值稠密；任意其他半径由稍大的正则半径取极限上界。图像是整函数的图像，落在闭球内的部分紧，分片光滑区域上的散度公式合法。图像没有覆盖重数，由上一题，外部面积上界给内在体积增长。若 $2\le m\le5$，正文定理即说明它的像为仿射平面。该平面是整张图像所以不能垂直，必为某个仿射函数的图像，即 $h$ 为仿射函数。这里没有断言 $m=5$ 是结论的最高成立维数。

在推导 $m$ 维图像球内体积界时，球面半径可任取正则值；对其他半径 $L$ 取正则半径 $L_j>L$ 且 $L_j\downarrow L$，由球包含及连续的上界 $L_j^m$ 直接得到相同估计。无需假定非正则半径上的图像与球面也横截。

</div>

## 第七十四章

<div data-mb-solution="ch74-ex01-answer" data-mb-for="ch74-ex01">

**练习 74.1 解。** 若 $r\le d$，平面球部分为空（临界相切点无体积）；若 $r>d$，平面内的半径为 $\sqrt{r^2-d^2}$。故
$$
 V(r)=\omega_m(r^2-d^2)^{m/2},\qquad
 \Theta(r)=(1-d^2/r^2)^{m/2}.
$$
后式直接求导得 $\Theta'(r)=md^2r^{-3}(1-d^2/r^2)^{m/2-1}>0$。另一方面，平面上 $|(F-p)^\perp|^2=d^2$ 恒定；在距离层上 $|\nabla\rho|=\sqrt{r^2-d^2}/r$，层面积为 $m\omega_m(r^2-d^2)^{(m-1)/2}$。代 (74.4) 的导数形式并除以 $\omega_m$，所得恰为上面的 $\Theta'(r)$。因中心不在像内，$r<d$ 时密度比为零，而大半径下它趋于一。

</div>

<div data-mb-solution="ch74-ex02-answer" data-mb-for="ch74-ex02">

**练习 74.2 解。** 当 $r<c$ 时，悬链面未进入球内。对 $r>c$，记 $T>0$ 满足 $r^2=c^2(\cosh^2T+T^2)$；它唯一，因为括号在 $T>0$ 严格增到无穷。球内部分恰为 $-T<s<T$，由 (67.2) 积分，
$$
 V(r)=2\pi c^2\int_{-T}^T\cosh^2s\,ds
      =2\pi c^2(T+\sinh T\cosh T).
$$
单位二维球的体积为 $\pi$，因此 $\Theta(r)=2(T+\sinh T\cosh T)/(\cosh^2T+T^2)$。当 $r\to\infty$ 时，$T\to\infty$；分子分母同时除以 $\cosh^2T$，得到极限 $2$。该浸入亦适当：环境范数有界即可控制 $|s|$，而角向参数属于紧圆周。这给出从零非减并趋于二的归一体积密度。

当 $r=c$ 时，开球与悬链面也未相交；即使采用闭球，交集仅为腰部圆周，二维面积为零。

</div>

<div data-mb-solution="ch74-ex03-answer" data-mb-for="ch74-ex03">

**练习 74.3 解。** 由自由边界 $dF(\nu)=F/R$，边界上 $|\nabla\rho|=1$，且 $(F-p)^\perp=0$（此处取 $p$ 为球心）。原流形紧且内部 $\rho<R$，所以对充分接近 $R$ 的正则半径，所有层面都落在边界的光滑法向邻域，$|\nabla\rho|$ 在其中有正下界。由隐函数定理，层面积密度在边界附近光滑趋于边界面积密度。代入导数公式，

由于边界上的外法向导数 $\partial_\nu\rho=1$，在足够窄的紧边界领上，$\rho$ 可用作横向坐标，梯度处处非零；而领以外的紧集 $\rho$ 的最大值严格小于 $R$，所以充分靠近 $R$ 的所有半径都是正则半径，非仅某个正则子序列。
$$
 \Theta'(r)=\omega_m^{-1}r^{-m}
       \int_{\{\rho=r\}}\frac{1-|\nabla\rho|^2}{|\nabla\rho|}\,dS_g
          \longrightarrow0.
$$
仅知外端点处导数趋于零，既不能推出所有更小半径的导数为零，也不能推出某个半径的密度等于一。例如临界悬链面满足相应自由边界条件，但不是平面。

</div>

<div data-mb-solution="ch74-ex04-answer" data-mb-for="ch74-ex04">

**练习 74.4 解。** 定义域取两个 Euclidean $m$ 维平面的不交并，分别按所给的两个过 $p$ 的平面作等距嵌入，得到适当极小浸入。两张平面在任意球内分别有面积 $\omega_m r^m$，所以按定义域计数的 $V(r)=2\omega_m r^m$、$\Theta(r)=2$，中心的原像数也为二。每张平面内径向位置向量都切于自身，因此 (74.4) 的右侧恒为零。这两张平面仍然不同；余量为零只确定径向切性，并不会替代密度一及原像唯一性的条件。

</div>

<div data-mb-solution="ch74-ex05-answer" data-mb-for="ch74-ex05">

**练习 74.5 解。** 由 (74.5)，中心小球密度趋于某个正整数 $d\ge1$。单调性给 $1\le d\le\Theta(r)\le\lim_{b\to\infty}\Theta(b)=1$，所以任意半径 $\Theta(r)=1$。应用第 74.3 节，对每个任意大的半径，球内是一张通过中心的单层平面球；这些平面都由中心唯一原像的切平面确定，因而完全相同。取所有半径的并即得整个像为单层平面且浸入为全局等距。

</div>

## 第七十五章

<div data-mb-solution="ch75-ex01-answer" data-mb-for="ch75-ex01">

**练习 75.1 解。** 取球面上 $p$ 为北极，极角记为 $\theta$，则环境弦长的平方是 $2R^2(1-\cos\theta)$。条件弦长小于 $r$ 对应一个球冠，其高度 $R(1-\cos\theta)$ 的上端值为 $r^2/(2R)$。球冠面积由积分 $2\pi R^2\int_0^{\theta_{\max}}\sin\theta\,d\theta$ 得 $2\pi R\cdot r^2/(2R)=\pi r^2$。所以归一面积比为一，竟对全部 $0<r<2R$ 恒定。但球面的平均曲率大小为 $1/R$ 而非零，不满足 (74.4) 的极小性前提。第 75.1 节的指数校正不等式不能升级为极小浸入的精确余量恒等式。

</div>

<div data-mb-solution="ch75-ex02-answer" data-mb-for="ch75-ex02">

**练习 75.2 解。** $s_\beta(r)=r+\beta^2r^3/6+O(r^5)$，故
$$
 s_\beta(r)^{m-1}=r^{m-1}\left[1+\frac{m-1}{6}\beta^2r^2+O(r^4)\right].
$$
逐项积分得到 $I(r)=\frac{r^m}{m}[1+\frac{m(m-1)}{6(m+2)}\beta^2r^2+O(r^4)]$。两者相除，
$$
 \xi(r)=\frac{r}{m}\left[1-\frac{m-1}{3(m+2)}\beta^2r^2+O(r^4)\right].
$$
前导项为 $r/m$，三次修正为负；在零曲率模型中 $s(r)=r$、$I(r)=r^m/m$，所以 $\xi(r)=r/m$ 恰好成立。

以展开的三次项写，$\xi(r)=r/m-(m-1)\beta^2 r^3/[3m(m+2)]+O(r^5)$；固定 $\beta,m$ 时这是 $r\downarrow0$ 的展开，并非大半径近似。

</div>

<div data-mb-solution="ch75-ex03-answer" data-mb-for="ch75-ex03">

**练习 75.3 解。** 全测地子空间以经过 $p$ 的径向测地线为自身的径向测地线，故在其中 $\rho$ 就是内在距离、$|\nabla_g\rho|=1$（中心除外）。极坐标面积元给
$$
 V(r)=m\omega_m\int_0^r s_\beta(t)^{m-1}\,dt=m\omega_m I(r),
 \qquad \int_{\{\rho=r\}}|\nabla\rho|\,dS_g=m\omega_m s_\beta(r)^{m-1}.
$$
因此 (75.2) 的额外项含因子 $1-|\nabla_g\rho|^2=0$，散度恰为一；乘层积分以 $\xi=I/s_\beta^{m-1}$ 后正好给 $V(r)$。归一比恒为一，故 (75.3) 确实取等。

</div>

<div data-mb-solution="ch75-ex04-answer" data-mb-for="ch75-ex04">

**练习 75.4 解。** 当 $t\to\infty$，$s_\beta(t)\sim e^{\beta t}/(2\beta)$。因为 $m\ge2$，其 $(m-1)$ 次幂有正指数增长；积分后（例如对积分与 $e^{(m-1)\beta r}$ 作 l'Hôpital 比较）得
$$
 I(r)\sim \frac{e^{(m-1)\beta r}}{(m-1)\beta(2\beta)^{m-1}} .
$$
因此 $V(r)\ge d\,m\omega_m I(r)$ 给一个正的指数主阶下界。对于任意固定实指数 $k$，$e^{(m-1)\beta r}/r^k\to\infty$，故不可能有 $V(r)\le C r^k$ 对全部充分大 $r$ 成立。这说明环境的负曲率改变了外部球内的必要体积增长率。

</div>

<div data-mb-solution="ch75-ex05-answer" data-mb-for="ch75-ex05">

**练习 75.5 解。** 在双曲空间固定任意中心 $p$，函数 $f(x)=\cosh(\beta d_X(p,x))$ 全局光滑：在中心可用法坐标中的偶幂级数，在其余点由无割点的距离函数。其 Hessian 等于 $\beta^2 f g_X$，故沿任一极小等距浸入，$\Delta_g(f\circ F)=m\beta^2(f\circ F)$（取切空间迹且平均曲率项为零）。若定义域闭且正维，左侧积分为零，而右侧积分严格为正，因为 $f\ge1,\beta>0$。矛盾。这个论证仅把环境中的一个光滑函数拉回，不要求在可能自交的超曲面上存在全局距离坐标。

</div>

## 第七十六章

<div data-mb-solution="ch76-ex01-answer" data-mb-for="ch76-ex01">

**练习 76.1 解。** 在 $\mathbb C$ 中，$g=z^k$ 全纯无极点，$\eta=2\,dz$ 无零点，所以 (76.4) 给出全纯而处处非零的空向量一形式。其三个系数均为多项式，有全纯原函数，故满足所有实部周期条件。由 (76.5) 及 $g'=kz^{k-1}$，
$$
 ds^2=(1+|z|^{2k})^2|dz|^2,\qquad
 K=-\frac{4k^2|z|^{2k-2}}{(1+|z|^{2k})^4}.
$$
当 $k=1$ 时，分子中的 $|z|^0$ 约定恒为一（包括原点）；若 $k>1$，则原点曲率为零，但诱导度量仍严格正定，故并非浸入的分歧点。

</div>

<div data-mb-solution="ch76-ex02-answer" data-mb-for="ch76-ex02">

**练习 76.2 解。** 在去掉原点的盘上，代 (76.4) 并约去极点得
$$
 \boldsymbol\phi=
 \left(\tfrac12(z^{2k}-1),\tfrac i2(z^{2k}+1),z^k\right)dz .
$$
这份形式在原点的系数为 $(-1/2,i/2,0)$，非零。诱导度量由 (76.5) 化为 $\frac14(1+|z|^{2k})^2|dz|^2$，所以在原点也为正。法向由 $g$ 的极点趋到 $(0,0,1)$；也可由所算的原点系数直接取两切向量的外积得同一符号。若 $\eta$ 的零阶小于 $2k$，$g^2\eta$ 留有极点，至少 $\phi_1,\phi_2$ 不再全纯；若零阶大于 $2k$，三个系数在原点皆零，失去浸入性。

对应的全纯形式在整个坐标盘上无极点且处处非零；坐标盘单连通，故存在全纯原函数，实部周期也自动满足。

</div>

<div data-mb-solution="ch76-ex03-answer" data-mb-for="ch76-ex03">

**练习 76.3 解。** 若 $\eta=dz/z$，(76.4) 的三个系数为
$$
 \tfrac12(z^{-1}-z),\qquad \tfrac i2(z^{-1}+z),\qquad 1 .
$$
留数向量为 $(1/2,i/2,0)$，正绕原点一圈的周期为 $(\pi i,-\pi,0)$，实部非零。虽在局部得到极小浸入，却无法定义在整个穿孔平面上。若 $\eta=dz/z^2$，三个留数分别为 $0,0,1$，周期为 $(0,0,2\pi i)$，实部为零。穿孔平面上任意闭路对这个唯一奇点的周期，是上述基本周期的整数倍（留数公式），所以满足全局周期条件。两种数据在定义域内均无零点问题；区别恰在周期。

</div>

<div data-mb-solution="ch76-ex04-answer" data-mb-for="ch76-ex04">

**练习 76.4 解。** $(e^{i\alpha}\boldsymbol\phi)\cdot(e^{i\alpha}\boldsymbol\phi)=e^{2i\alpha}(\boldsymbol\phi\cdot\boldsymbol\phi)=0$，且 Hermitian 平方范数不变；所以局部诱导度量不变，也没有产生分歧。初始满足 (76.2)，故每条闭路周期为 $i v$，其中 $v$ 是实向量。乘以 $e^{i\alpha}$ 的实部成为 $-\sin\alpha\,v$。若至少一条闭路的 $v\ne0$，所有实部仍为零恰在 $\sin\alpha=0$ 即 $\alpha\in\pi\mathbb Z$。若本来所有周期都为零，则任意相位都可整体使用。

</div>

<div data-mb-solution="ch76-ex05-answer" data-mb-for="ch76-ex05">

**练习 76.5 解。** 由 (76.7)，$K\,dA=-4k^2 |z|^{2k-2}(1+|z|^{2k})^{-2}\,dx\,dy$。极坐标积分并令 $s=r^{2k}$，
$$
 \int_{\mathbb C}K\,dA
  =-8\pi k^2\int_0^\infty\frac{r^{2k-1}\,dr}{(1+r^{2k})^2}
  =-4\pi k\int_0^\infty(1+s)^{-2}\,ds=-4\pi k .
$$
由练习 76.1 的度量 $ (1+|z|^{2k})^2|dz|^2\ge |dz|^2$，诱导距离的 Cauchy 列在 Euclidean 意义下也 Cauchy，收敛于某点 $z_0$；在 $z_0$ 附近的小闭盘中度量同 Euclidean 度量具有统一的比较上下界，所以也在诱导距离下收敛。故完备；这一论证不使用环境映射的单射性。

</div>

## 第七十七章

<div data-mb-solution="ch77-ex01-answer" data-mb-for="ch77-ex01">

**练习 77.1 解。** 令 $x=0$，有 $F(0,y)=(0,-y+y^3/3,-y^2)$。在 $y=\pm\sqrt3$ 都得到 $(0,0,-3)$。由 $g=z=i y$ 与 (76.6)，两单位法向为
$$
 (0,\sqrt3/2,1/2),\qquad (0,-\sqrt3/2,1/2).
$$
它们既不相等也不互为负向，故各自的垂直二维切平面不同。这两个正则局部图像在同一个点相交，不能并作一张局部单层嵌入图。

注意不同的参数点具有同一环境位置而其法线并非彼此平行，故两个切平面确实不同；这比单纯不单射更具体地说明了该处的自交性质。

</div>

<div data-mb-solution="ch77-ex02-answer" data-mb-for="ch77-ex02">

**练习 77.2 解。** 改用 $r=\sinh s$，螺旋面成为 $(r\sin\theta,-r\cos\theta,-\theta)$。固定 $r$、角度增加 $2\pi$，水平位置复原，竖直下降 $2\pi$，是有向螺距。对 $r,\theta$ 求导，两条切向量正交，长度平方分别为 $1$ 与 $1+r^2$，故度量为 $dr^2+(1+r^2)d\theta^2$。由 $dr=\cosh s\,ds$，该式退回 (77.4)。

</div>

<div data-mb-solution="ch77-ex03-answer" data-mb-for="ch77-ex03">

**练习 77.3 解。** 角度增加 $2k\pi$ 的原函数周期是 $(0,0,2k\pi i)$，新位置差因而为 $(0,0,-2k\pi\sin\alpha)$。因为 $k>0$，它消失仍等价于 $\sin\alpha=0$，没有额外允许的相位。

在覆盖平面上，若原来的切向量为 $C_s,C_\theta$，则 $\boldsymbol\phi_\alpha$ 的复系数是 $e^{i\alpha}(C_s-i C_\theta)$。分别取实部与负虚部得到
$$
 (F_\alpha)_s=\cos\alpha\,C_s+\sin\alpha\,C_\theta,\qquad
 (F_\alpha)_\theta=-\sin\alpha\,C_s+\cos\alpha\,C_\theta .
$$
两初始切向量之间为正交线性混合，保留各自长度及其内积。变化的是位置积分与整体闭合条件，而非第一基本形式。

</div>

<div data-mb-solution="ch77-ex04-answer" data-mb-for="ch77-ex04">

**练习 77.4 解。** 由 (77.4)，$K\,dA=-\operatorname{sech}^2s\,ds\,d\theta$。在指定参数带上，
$$
 \int_{-L}^{L}\int_{\mathbb R}K\,dA
      =-2L\int_{\mathbb R}\operatorname{sech}^2s\,ds=-4L .
$$
取 $L=\pi$，得到与一圈悬链面相同的 $-4\pi$；但螺旋面该带两个侧端在空间中没有重合。继续扩展角参数则积分按 $L$ 线性发散，而悬链面的定义域角参数本来只计一圈。

</div>

<div data-mb-solution="ch77-ex05-answer" data-mb-for="ch77-ex05">

**练习 77.5 解。** 对 (77.3) 直接求导，
$$
 H_s-iH_\theta
 =(\cosh s\sin\theta-i\sinh s\cos\theta,\
       -\cosh s\cos\theta-i\sinh s\sin\theta,\ i)
 =(-i\sinh z,-\cosh z,i).
$$
故 $\boldsymbol\phi_H=(-i\sinh z,-\cosh z,i)\,dz$，其第一分量减 $i$ 倍第二分量为 $\eta_H=i(\cosh z-\sinh z)\,dz=i e^{-z}dz$。第三分量除以这份一形式给 $g_H=e^z$。相较于悬链面数据，亚纯函数相同而 $\eta$ 恰乘了 $i$，所以全体形式为 $i\boldsymbol\phi_C$；这正是共轭相位。重新推导没有预设这种表示，只从参数的实导数中恢复数据。

</div>

## 第七十八章

<div data-mb-solution="ch78-ex01-answer" data-mb-for="ch78-ex01">

**练习 78.1 解。** 极点阶为 $k=2$，因此长度指数 $b=l-4$，仅就原点的长度计算，完备恰在 $l\le3$。展开三个微分系数：
$$
 \boldsymbol\phi
  =\left(\tfrac12(z^l-z^{l-4}),
           \tfrac i2(z^l+z^{l-4}),z^{l-2}\right)dz .
$$
若 $l=2$，三个分量均无 $z^{-1}$ 项，留数皆零，周期合法；此时 $b=-2$，原点完备。若 $l=3$，前两分量的留数为 $-1/2,i/2$，第三个为零；第二个留数非实，故周期不合法。虽 $b=-1$ 给出的局部长度积分发散，却不能成为整个穿孔盘上的单值极小浸入。若 $l=4$，三个分量在原点全纯无留数，周期合法；但 $b=0$，原点距离有限，所以作为删除原点的曲面在该端不完备。

对于 $l=4$ 的情形，Weierstrass 微分在原点有非零全纯延拓，故可通过填回缺点消除这一人工删除造成的不完备端；但题目明确讨论穿孔盘，故原点端仍不完备。

</div>

<div data-mb-solution="ch78-ex02-answer" data-mb-for="ch78-ex02">

**练习 78.2 解。** 设三分量的留数组成向量 $v$。绕缺点的小环周期为 $2\pi i v$，当 $v$ 为实向量时，周期为纯虚向量。反之，若所有分量至多有单极点，可写成局部展开 $\boldsymbol\phi=(v/z+\boldsymbol h(z))dz$，其中 $\boldsymbol h$ 全纯。空向量条件中 $z^{-2}$ 的系数为 $v\cdot v=0$。实部周期为零又要求 $v$ 为实向量；实 Euclidean 内积的 $v\cdot v=0$ 迫使 $v=0$，与非零留数假设矛盾。因此上述单极点情形不能产生满足实部周期条件的非零向量留数。

</div>

<div data-mb-solution="ch78-ex03-answer" data-mb-for="ch78-ex03">

**练习 78.3 解。** 若球面有缺点，可把其中一点移到无穷远，于是其余缺点为有限多个平面点。在穿孔平面上，任一闭曲线的每个复一形式积分，都由留数公式等于 $2\pi i$ 乘以有限各极点留数按绕数的整数线性组合。因为形式在其他处全纯，且绕数是整数，若各留数为实数（逐分量），这些积分就是纯虚数，实部为零。无穷远的留数则由紧球面上的总留数为零确定。这给全部周期条件，而无需额外的亏格闭路；若换成正亏格紧化，就不能再用这一平面留数论证代替那些闭路。

若只删去一个点，移该点至无穷远后剩余定义域为 $\mathbb C$，任一全纯一形式有原函数，周期自动为零；若没有删点，球面的全纯一形式恒为零。上述论证仅针对周期条件，不额外断言存在满足非退化条件的极小浸入。

</div>

<div data-mb-solution="ch78-ex04-answer" data-mb-for="ch78-ex04">

**练习 78.4 解。** $g$ 在 $z=\pm i$ 有单极点，$\eta$ 在这两个点恰有二阶零，其他有限点非零，所以非退化条件成立。代 (76.4) 后，$g^2\eta=(z^2-1)^2dz$、$g\eta=(z^2-1)(z^2+1)dz$，故各分量均有多项式系数，拥有全平面原函数，实部周期合法。

在 $w=1/z$ 的无穷远坐标中，$g=(1-w^2)/(1+w^2)$ 有有限值，$\eta=-(1+w^2)^2w^{-6}dw$，所以 $l=-6,k=0,b=-6$，这个唯一缺点是完备端。映射 $g$ 有两个单极点，故次数为二，(78.4) 给总曲率 $-8\pi$。

</div>

<div data-mb-solution="ch78-ex05-answer" data-mb-for="ch78-ex05">

**练习 78.5 解。** 若 $g$ 恒定，则 (76.6) 给恒定单位法向 $n$；所有 $dF(X)$ 都与该向量正交，故 $\langle F,n\rangle$ 是常数，像在一个仿射平面内。作为到该平面的等距浸入，它是局部等距微分同胚。由完备性，从固定点以任意映到指定直线速度的初始切向量出发，定义域测地线可走任意长时间，且其环境像是该速度的直线，故覆盖整个平面。若不同定义域点有同一像，Hopf–Rinow 给二者之间的非零速最短测地线；其像为非零速直线，两端不可能同一点，矛盾。于是是全局等距微分同胚。过程中只用完备性及局部等距，不需要先假设适当性。

</div>

## 第七十九章

<div data-mb-solution="ch79-ex01-answer" data-mb-for="ch79-ex01">

**练习 79.1 解。** 平面数据在无穷远用 $w=1/z$，得 $g$ 恒零、$\eta=-w^{-2}dw$，故 $b_\infty=-2$、端部阶数为二。$\gamma=0,d=0,n=1$，满足 $2d=-2+2=0$。Enneper 数据中 $g=1/w$、$\eta=-2w^{-2}dw$，故 $b_\infty=-2-2=-4$、端部阶为四，$\gamma=0,d=1$，满足 $2d=-2+4=2$。悬链面在 $0$ 处 $g$ 有限、$\eta$ 阶为 $-2$，故 $b_0=-2$；在无穷远，$g$ 有单极点、$\eta=-dw$ 阶为零，所以 $b_\infty=0-2=-2$。$\gamma=0,d=1$，两端阶数的和为四，仍满足 (79.1)。

</div>

<div data-mb-solution="ch79-ex02-answer" data-mb-for="ch79-ex02">

**练习 79.2 解。** 总曲率 $-8\pi$ 给出 $d=2$，因此 $n\le d-\gamma+1=3-\gamma$。若 $\gamma=0$，至多三个端部；$\gamma=1$ 时至多两个端部；$\gamma=2$ 时至多一个端部（假定端部集非空）。这些是由整数阶数关系导出的必要条件。相应亚纯函数的存在性、一形式的零点约束及全部闭路的实部周期仍须另行验证，故这些组合不一定均可实现。

还可明确看出这些上界未必可实现：$d=2$、$\gamma=2$、$n=1$ 时 (79.1) 强制唯一端部阶为二，但尚缺在给定亏格二曲面上满足上述除子和实周期的具体构造；不能将必要整数关系当作充分条件。

</div>

<div data-mb-solution="ch79-ex03-answer" data-mb-for="ch79-ex03">

**练习 79.3 解。** 由 (79.1)，$\sum_j m_j=2d-2\gamma+2$ 为偶数。若 $d=\gamma+n-1$，则该和恰为 $2n$，又每项 $m_j\ge2$，故全体项都为二。若一个端部为三，它贡献奇数；其余端部阶数的和必须同为奇数，因而其他端部中奇数阶的数量为奇数，至少还要有一个奇数阶端部。仅有一个奇数阶端部的列表不可能满足 (79.1)。

</div>

<div data-mb-solution="ch79-ex04-answer" data-mb-for="ch79-ex04">

**练习 79.4 解。** 环境旋转在前两坐标作用为
$$
 \phi_1'=\cos\theta\,\phi_1-\sin\theta\,\phi_2,\qquad
 \phi_2'=\sin\theta\,\phi_1+\cos\theta\,\phi_2
$$
且 $\phi_3'=\phi_3$。故 $\phi_1'-i\phi_2'=e^{-i\theta}(\phi_1-i\phi_2)$，即 $\eta'=e^{-i\theta}\eta$；从 $g'=\phi_3'/\eta'$ 得 $g'=e^{i\theta}g$。若原数据 $g=z,\eta=Cdz$，先换参数为 $\zeta=e^{i\theta}z$，此时 $g=e^{-i\theta}\zeta,\eta=Ce^{-i\theta}d\zeta$；再作该环境旋转，$g$ 回到 $\zeta$，$\eta$ 成为 $Ce^{-2i\theta}d\zeta$。取 $\theta=\arg(C)/2$ 后系数正实，配合正尺度伸缩即回到标准 Enneper 的系数 $2$。

</div>

<div data-mb-solution="ch79-ex05-answer" data-mb-for="ch79-ex05">

**练习 79.5 解。** 在等温坐标中有 $J\partial_x=\partial_y$、$J\partial_y=-\partial_x$。对于切向量 $V$，由 $\boldsymbol\phi=(F_x-iF_y)(dx+i\,dy)$ 得
$$
 \operatorname{Im}\boldsymbol\phi(V)=F_x\,dy(V)-F_y\,dx(V)
                                  =dF(-JV).
$$
因此沿正向环积分得到所定义的通量 $\operatorname{Im}\int_\gamma\boldsymbol\phi=2\pi\operatorname{Res}\boldsymbol\phi$，最后一等式用了留数实性。紧化曲面上的每个亚纯一形式的留数总和为零，且它们在 $M$ 内全纯，所以所有端部通量向量之和为零。标准悬链面 $g=z,\eta=dz/z^2$ 的三个微分在 $0$ 的留数为 $(0,0,1)$，因此通量为 $(0,0,2\pi)$；无穷远端的留数是其相反向量，通量为 $(0,0,-2\pi)$。若改用每个环的另一侧余法向，所有通量共同反号，但平衡式不变。

在通量计算中，$t$ 是按诱导度量归一化的单位切向，沿闭环有 $V\,ds=d\gamma$，因此这里的复微分积分并不额外依赖闭路的参数速率。每个端部环的正向均相对于该缺点的局部复坐标而言，特别是无穷远处须采用局部坐标 $w=1/z$。

</div>

## 第八十章

<div data-mb-solution="ch80-ex01-answer" data-mb-for="ch80-ex01">

**练习 80.1 解。** 球面内的极小性与球面径向第二基本形式由 (64.2) 给出 $\boldsymbol{\mathcal H}_0=-mF_0/R^2$，纯为径向法向。令 $s(t)=\sqrt{1-2mt/R^2}$，$F_t=s(t)F_0$。由度量的缩放，$\boldsymbol{\mathcal H}_t=s^{-1}\boldsymbol{\mathcal H}_0=-mF_0/(sR^2)$；而 $\partial_t F_t=s'F_0=-mF_0/(sR^2)$，二者相等。记初始体积为 $V_0$，则
$$
 V_t=s^mV_0,\qquad
 V'_t=-\frac{m^2}{s^2R^2}V_t .
$$
又 $|\boldsymbol{\mathcal H}_t|^2=m^2/(s^2R^2)$ 为空间常数，故后式正好是 (80.2) 的积分，且 $s>0$ 时仍是浸入。

流的光滑存在区间为 $0\le t<R^2/(2m)$，并在右端趋向常值映射；对于非空正维初始浸入，该极限不能作为同维光滑浸入继续。

</div>

<div data-mb-solution="ch80-ex02-answer" data-mb-for="ch80-ex02">

**练习 80.2 解。** 因 $b$ 为不随空间及时间变化的环境向量，线性取内积与时间和空间 Laplace 都交换，$\partial_t\langle b,F_t\rangle=\langle b,\Delta_{g_t}F_t\rangle=\Delta_{g_t}\langle b,F_t\rangle$。由最大值原理，
$$
 \langle b,F_t(x)\rangle\le\max_{y\in M}\langle b,F_0(y)\rangle
$$
对所有 $b$ 同时成立。令 $K$ 为初始像闭凸包；若有 $z=F_t(x)\notin K$，取 $K$ 中离 $z$ 最近的点 $y$，令 $b=z-y$。沿 $K$ 中任一点 $q$ 与 $y$ 的线段的距离平方对起点求导，得 $\langle b,q-y\rangle\le0$，但 $\langle b,z-y\rangle=|b|^2>0$。这与前面的最大值界冲突。因而每个 $F_t(x)$ 都在 $K$ 中。

此处最近点存在，因为非空闭凸集上的距离平方在任意有界子水平集上达到最小值；只需选 $q$ 为初始像中的任意一点，便得 $\max_{q\in F_0(M)}\langle b,q\rangle\le\langle b,y\rangle<\langle b,z\rangle$，直接矛盾。

</div>

<div data-mb-solution="ch80-ex03-answer" data-mb-for="ch80-ex03">

**练习 80.3 解。** 写 $F_t(\omega,x)=(r(t)\omega,x)$，$\omega\in S^p(1)$、$x\in\mathbb R^{m-p}$。球面方向的第二基本形式在单位向量上为 $-n/r$，其中 $n=(\omega,0)$；平直方向为零。因此 $\boldsymbol{\mathcal H}=-pn/r$，$\partial_tF=r'n$，由 $r'=-p/r$ 得 $r^2=R^2-2pt$。诱导体积元在固定参数下为 $r^p d\omega\,dx$，导数是 $-p^2/r^2$ 倍，等于 $-|\boldsymbol{\mathcal H}|^2$ 倍。尽管局部密度公式成立，但任意 $r>0$ 时全柱的体积和曲率平方积分均为无穷，不能把两个无穷量写成总体积的有限导数。

</div>

<div data-mb-solution="ch80-ex04-answer" data-mb-for="ch80-ex04">

**练习 80.4 解。** 若 $f(x,t)=a\cdot x+c$，Hessian 为零，故方程右端为零，且时间导数也为零。若 $f(x,t)=u(x_1,t)$，其余二阶偏导数为零，只余
$$
 u_t=\frac{u_{x_1x_1}}{1+u_{x_1}^2}.
$$
主部的最小特征值为 $1/(1+|Df|^2)$。例如一列初始图像 $u_j(x_1)=\sin(jx_1)$ 的函数值统一有界于一，而 $|u_j'(0)|=j$，使初始系数在零点处为 $1/(1+j^2)$。因此单纯给出函数值的统一界并不保证主部的统一椭圆性；这个例子是对函数值约束的反例，不是声称这些时间不变的正弦函数满足流方程。

</div>

<div data-mb-solution="ch80-ex05-answer" data-mb-for="ch80-ex05">

**练习 80.5 解。** 写 $\tau=t/s^2$；$G_t=sF_\tau$ 的诱导度量 $\tilde g_t=s^2g_\tau$，空间 Laplace 按 $s^{-2}$ 缩放，于是
$$
 \boldsymbol{\mathcal H}_{G_t}
   =\Delta_{\tilde g_t}G_t=s^{-1}\Delta_{g_\tau}F_\tau
   =s^{-1}\boldsymbol{\mathcal H}_{F_\tau}
   =\partial_tG_t .
$$
时间区间为 $[0,s^2 T)$；固定参数上的长度乘 $s$，度量乘 $s^2$，平均曲率迹向量乘 $s^{-1}$，体积元乘 $s^m$。密度时间导数的缩放因子为 $s^{m-2}$，曲率平方乘体积元也为 $s^{m-2}$，故体积元演化式与抛物缩放相容。

</div>

## 第八十一章

<div data-mb-solution="ch81-ex01-answer" data-mb-for="ch81-ex01">

**练习 81.1 解。** 逆时针圆的 $n$ 指向圆心，$k=1/r$，故 $r'=-1/r$ 并且
$$
 r(t)=\sqrt{R^2-2t},\qquad k(t)=\frac1{\sqrt{R^2-2t}}.
$$
在 $0\le t<R^2/2$ 上空间曲率恒定，$k_{ss}=0$，时间导数 $k_t=-r'/r^2=k^3$ 正好满足 (81.3)。长度 $L=2\pi r$ 给 $L'=-2\pi/r=-k^2L$；面积 $A=\pi r^2$ 给 $A'=-2\pi$。因此三个演化式在这个精确模型上同时成立。

</div>

<div data-mb-solution="ch81-ex02-answer" data-mb-for="ch81-ex02">

**练习 81.2 解。** 由 $v_t=\langle T,\partial_u(kn+bT)\rangle$ 得 $v_t/v=b_s-k^2$，故 $[\partial_t,\partial_s]=(k^2-b_s)\partial_s$。进一步
$$
 T_t=\partial_s(kn+bT)+(k^2-b_s)T=(k_s+bk)n .
$$
所以 $n_t=-(k_s+bk)T$，从 $k=\langle\partial_sT,n\rangle$ 求时间导数，得到
$$
 k_t=\partial_s(k_s+bk)+(k^2-b_s)k
    =k_{ss}+k^3+b k_s .
$$
又 $\partial_t(ds)=(b_s-k^2)ds$，由周期性 $\int b_s\,ds=0$，故长度演化仍为 $L'=-\int k^2ds$。额外的曲率输运项来自重参数化。

</div>

<div data-mb-solution="ch81-ex03-answer" data-mb-for="ch81-ex03">

**练习 81.3 解。** 对 $x$ 求导得到
$$
 w_t=\partial_x\left(\frac{w_x}{1+w^2}\right)
     =\frac{w_{xx}}{1+w^2}-\frac{2w w_x^2}{(1+w^2)^2}.
$$
在已有光滑解的紧时间段内系数 $1/(1+w^2)>0$。若 $w-\epsilon(t-t_0)$ 在初时 $t_0$ 之后取得超初始最大值的全局最大值，则 $w_x=0$、$w_{xx}\le0$，而且 $w_t\ge\epsilon$；方程右端非正，矛盾。令 $\epsilon\downarrow0$ 得到从任意 $t_0$ 开始最大斜率不增。对 $w+\epsilon(t-t_0)$ 的最小值同理，最小斜率不减。

</div>

<div data-mb-solution="ch81-ex04-answer" data-mb-for="ch81-ex04">

**练习 81.4 解。** 在固定周期参数 $u$ 上求导，再改写为弧长积分：
$$
 \frac d{dt}\int k\,ds
  =\int(k_t-k^3)\,ds=\int k_{ss}\,ds=0.
$$
最后一步因为 $k_s$ 沿周期闭合，端值相消。这只需要曲线是光滑正则的周期浸入并严格满足法向流方程，不要求它嵌入、凸、或曲率在某处非负。因此总有向曲率的守恒强于只针对简单正向曲线的匀速面积公式。

如果转数为任意整数 $j$，同一守恒量是 $2\pi j$，所以 (81.5) 也给出有向面积的线性演化，斜率为 $-2\pi j$。这里有向面积公式本身并不需要简单性，简单性仅用于把它识别为实际所围区域面积。

</div>

<div data-mb-solution="ch81-ex05-answer" data-mb-for="ch81-ex05">

**练习 81.5 解。** 直接沿时间积分得到
$$
 D(0)-D(t)=2\int_0^t L(\tau)
   \left[\int\left(k-\frac{2\pi}{L(\tau)}\right)^2ds\right]\,d\tau.
$$
若 $t>0$ 且二者相等，右边连续非负被积函数须恒为零，且 $L(\tau)>0$。故每个时刻 $k=2\pi/L(\tau)>0$ 处处为常数。固定该时刻，以弧长 $s$ 为坐标，则切向角为 $\theta(s)=\theta(0)+ks$。积分 $\gamma_s=(\cos\theta,\sin\theta)$ 得
$$
 \gamma(s)=c+\frac1k(\sin\theta(s),-\cos\theta(s)),
$$
其中 $c$ 为常向量；沿一周 $ks$ 总变化 $2\pi$，所以曲线恰是一个圆。若 $t=0$，积分等号没有限制；结论应针对正长时间区间。

在固定时间的圆参数式中，$c$ 只需为该时刻的固定向量，结论已成立；进一步若写圆形解为 $c(t)+r(t)\omega$，其法向速度为 $c'(t)\cdot\omega+r'(t)$，须对所有 $\omega\in S^1$ 等于 $-1/r(t)$，分别取 $\omega$ 和 $-\omega$ 即得 $c'=0$ 与 $r'=-1/r$。因此正长等号区间中的圆形几何流具有固定圆心。

</div>

## 第八十二章

<div data-mb-solution="ch82-ex01-answer" data-mb-for="ch82-ex01">

**练习 82.1 解。** 写单位球的度量 $\sigma_{ij}$，向内法向为 $n=-\omega$。因为 $F=r\omega$，且单位球的径向第二基本形式沿向外法向为 $-\sigma_{ij}$，这里有
$$
 g_{ij}=r^2\sigma_{ij},\quad h_{ij}=r\sigma_{ij},\quad
 A^i{}_j=\frac1r\delta^i_j,\quad H=\frac mr .
$$
由于 $r'=-m/r$，
$$
 \partial_t g_{ij}=-2m\sigma_{ij},\quad
 \partial_t h_{ij}=-\frac mr\sigma_{ij},\quad
 \partial_t A^i{}_j=\frac m{r^3}\delta^i_j .
$$
空间中 $H$ 为常数，且 $(h^2)_{ij}=\sigma_{ij}$，故 (82.1) 的右端为 $-(m/r)\sigma_{ij}$，(82.2) 的右端为 $(m/r^3)\delta^i_j$。收缩球面上协变第二基本形式在固定角坐标中的分量减小，而形算子的特征值增大。

</div>

<div data-mb-solution="ch82-ex02-answer" data-mb-for="ch82-ex02">

**练习 82.2 解。** 由乘积公式，$(\partial_t-\Delta)H^2=2H(\partial_t-\Delta)H-2|\nabla H|^2=2SH^2-2|\nabla H|^2$。定义 $\mathring A=A-(H/m)I$、$U=|\mathring h|^2=\operatorname{tr}(\mathring A^2)=S-H^2/m$。将 (82.6) 减去上式的 $1/m$ 倍：
$$
 (\partial_t-\Delta)U
   =2SU-2\left(|\nabla A|^2-\frac{|\nabla H|^2}{m}\right)
   =2SU-2|\nabla\mathring A|^2 .
$$
最后一步因为 $\mathring A$ 无迹，且 $\nabla I=0$，每个导数的无迹部分与恒等变换正交。因此 $U_t-\Delta U\le2SU$。在任意紧时间段取 $C>2\max S$，令 $w=e^{-Ct}U$，得到 $w_t-\Delta w\le(2S-C)w$。若初始处处为零而后续某处 $w>0$，则时空正最大值在正时间取得，左端非负而右端严格负，矛盾。结合 $U\ge0$，可知 $U=0$ 一直保持。

</div>

<div data-mb-solution="ch82-ex03-answer" data-mb-for="ch82-ex03">

**练习 82.3 解。** 写 $b=2\nabla H/H$，则 $(\partial_t-\Delta-b\cdot\nabla)Q\le0$，且 $H>0$ 使各系数在紧光滑时间段上光滑。固定任意 $t_0$ 及后续时刻 $t_1$，令 $w=Q-\epsilon(t-t_0)$。若在 $[t_0,t_1]\times M$ 上有 $w>\max_M Q(t_0)$，则在某正时间的全局最大点有 $\nabla w=0,\ \Delta w\le0,\ \partial_t w\ge0$（末时可取左导数）。此处漂移项 $b\cdot\nabla w$ 恰为零，与漂移场的方向无关；而方程给左端不超过 $-\epsilon$，矛盾。令 $\epsilon\downarrow0$，得到 $\max_M Q(t_1)\le\max_M Q(t_0)$，从而尤其不超过初始最大值。

</div>

<div data-mb-solution="ch82-ex04-answer" data-mb-for="ch82-ex04">

**练习 82.4 解。** 若有 $\lambda_1<0$，则 $H-\lambda_1>H$，所以
$$
 S\ge\lambda_1^2+\frac{(H-\lambda_1)^2}{m-1}>
                                      \frac{H^2}{m-1},
$$
违反条件。若 $\lambda_1=0$，Cauchy–Schwarz 给 $S\ge H^2/(m-1)$，与假设合起来必须取等；其余所有主曲率因此同为 $H/(m-1)>0$，不能再有第二个零值。取向内法向的 $S^{m-1}(r)\times\mathbb R$ 有 $m-1$ 个 $1/r$ 与一个零，$H=(m-1)/r$，正好实现该列表。这表明点态非严格的比值条件不能仅靠代数推出严格正曲率。

在等号边界，依然有 $H>0$；零主曲率的其余 $m-1$ 项相等且为正，故该列表仅一个零。对严格夹挤情形，第 82.4 节的定量界给出更强的统一比值下界。

</div>

<div data-mb-solution="ch82-ex05-answer" data-mb-for="ch82-ex05">

**练习 82.5 解。** Cauchy–Schwarz 的等号条件要求所有主曲率相等，因此 $A=\lambda I$，$\lambda=H/m$。度量相容性下 Codazzi 变为 $(X\lambda)g(Y,Z)=(Y\lambda)g(X,Z)$。对任意单位 $X$，取单位 $Y\perp X$ 并令 $Z=Y$，得到 $X\lambda=0$。连通性给 $\lambda$ 恒定。若 $H>0$，$\lambda>0$，Weingarten 公式 $D_Xn=-\lambda dF(X)$ 推出
$$
 D_X(F+\lambda^{-1}n)=0 .
$$
所以 $F+\lambda^{-1}n=c$ 为固定中心，像落在半径 $\lambda^{-1}=m/H$ 的圆球上。因 $F$ 的微分满秩而参数域与球面的维数相等，逆函数定理给出它作为球面映射局部为微分同胚，像开；紧性给像闭；圆球连通且像非空，故像为完整圆球。不需要预先假定浸入没有重数。

也可由紧致域到连通球面的局部微分同胚得其为有限覆盖；题目只要求像为完整圆球，并不需要这个更强结论。

</div>

## 第八十三章

<div data-mb-solution="ch83-ex01-answer" data-mb-for="ch83-ex01">

**练习 83.1 解。** 半径 $r(t)=\sqrt{2m\tau}$，以 $\sigma_m$ 记单位 $m$ 维圆球面面积。由于整个球面到 $p$ 的距离恒为 $r$，
$$
 G_{p,T}(t)=(4\pi\tau)^{-m/2}e^{-m/2}\sigma_m(2m\tau)^{m/2}
           =\sigma_m\left(\frac{m}{2\pi e}\right)^{m/2}.
$$
迹向量为 $\boldsymbol{\mathcal H}=-mX/r^2=-X/(2\tau)$ 且 $X=X^\perp$，平方项为零。尽管极限加权面积是有限常数，球面却在 $t=T$ 坍缩到点，诱导度量完全退化，不满足 (83.6) 所要求的终时光滑浸入。

例如 $m=1$ 时该常数为 $\sqrt{2\pi/e}$，$m=2$ 时为 $4/e$。它们分别对应圆和二维圆球的收缩模型，而非光滑正维终点处的单层 Gaussian 密度。

</div>

<div data-mb-solution="ch83-ex02-answer" data-mb-for="ch83-ex02">

**练习 83.2 解。** 取 $p$ 在平面 $P$ 上的正交投影为坐标原点。若 $y\in\mathbb R^m$ 为正交坐标，则 $|F(y)-p|^2=|y|^2+d^2$，Gaussian 积分给
$$
 \int_P\rho_{p,T}\,dV
   =e^{-d^2/(4\tau)}(4\pi\tau)^{-m/2}
               \int_{\mathbb R^m}e^{-|y|^2/(4\tau)}dy
   =e^{-d^2/(4\tau)} .
$$
其时间导数为 $-d^2/(4\tau^2)$ 倍该值。在此例中 $\boldsymbol{\mathcal H}=0$，且 $|X^\perp|=d$ 为常数，故 (83.3) 右端的积分有定义，并与直接计算的导数相等。该计算基于 Gaussian 的可积性，并未假定任意非紧流的无穷远边界项均消失。

</div>

<div data-mb-solution="ch83-ex03-answer" data-mb-for="ch83-ex03">

**练习 83.3 解。** 记新时刻为 $t'=s^2t$，目标 $p'=sp,\ T'=s^2T$，新位置 $F'=sF$，故 $X'=sX,\ \tau'=s^2\tau$。核 $\rho'=(4\pi s^2\tau)^{-m/2}\exp(-s^2|X|^2/(4s^2\tau))=s^{-m}\rho$，而 $dV'=s^m dV$，所以 $\int \rho' dV'=\int\rho dV$。法空间不变，新曲率迹向量 $\boldsymbol{\mathcal H}'=s^{-1}\boldsymbol{\mathcal H}$，归一化径向分量也满足 $(X')^\perp/(2\tau')=s^{-1}X^\perp/(2\tau)$。于是平方项的倍率为 $s^{-2}$，$dt'=s^2dt$；其加权的时空积分在对应时间区间上完全不变。

</div>

<div data-mb-solution="ch83-ex04-answer" data-mb-for="ch83-ex04">

**练习 83.4 解。** 由 (80.3)，$(\partial_t-\Delta)u=0$，且对 $t\ge0$ 有 $u\ge0$，所以 (83.5) 给出 $\frac d{dt}\int u\rho\,dV\le0$。若终时仍是光滑浸入，在每个 $F_T^{-1}(p)$ 的原像点附近按照 (83.6) 换元，$u(\sqrt{\tau}z,T-\tau)\to|p-q|^2+2mT$，不依赖原像的选择。由于 $u$ 在紧参数域和闭时间段有有限上界，同一 Gaussian 支配估计及图外距离估计仍适用。因此
$$
 \lim_{t\uparrow T}\int_M u\rho\,dV=k(|p-q|^2+2mT).
$$
再由单调不增，每个早期时刻比这个极限大或相等。

具体地，可在 83.4 节的每个局部 Gaussian 被积式中乘以一致有界的 $u$，支配函数仍为可积 Gaussian 的常数倍，故权函数的极限与原像数相乘是合法的。

</div>

<div data-mb-solution="ch83-ex05-answer" data-mb-for="ch83-ex05">

**练习 83.5 解。** (83.3) 与 (83.6) 给 $G_{p,T}(t)\ge k$。若某 $t_0<T$ 取等，则由单调性及终时极限，$G_{p,T}$ 在 $[t_0,T)$ 上恒定。由 (83.4)，归一化像 $(F_t(M)-p)/\sqrt{T-t}$ 在每个紧子区间上经重参数化保持不变，因而对任何 $t\in[t_0,T)$ 的最大环境半径都相同，等于
$$
 C=\max_{x\in M}\frac{|F_{t_0}(x)-p|}{\sqrt{T-t_0}}<\infty.
$$
故 $\sup_{x\in M}|F_t(x)-p|\le C\sqrt{T-t}\to0$。终时连续性给 $F_T(x)=p$ 对所有 $x$ 成立，这不可能是正维浸入。因此严格不等式成立。非紧平面在第 83.2 题中可取等，正体现这一证明依赖紧参数域。

</div>

## 第八十四章

<div data-mb-solution="ch84-ex01-answer" data-mb-for="ch84-ex01">

**练习 84.1 解。** 用 $L=\partial_t-\Delta$，平方链式法则给 $L(v^2)=2vLv-2|\nabla v|^2$。由 (84.2) 得
$$
 L(v^2)=-2Sv^2-6|\nabla v|^2.
$$
所以梯度平方前的系数为六，而不是简单乘二所得的四；另两个单位正来自空间 Laplace 的平方乘积规则。取静态仿射平面，并选 $e$ 与其单位法向的内积为正，则 $S=0$，$v$ 为正常数，时间和空间导数均为零，等式两端同为零。

</div>

<div data-mb-solution="ch84-ex02-answer" data-mb-for="ch84-ex02">

**练习 84.2 解。** 写 $p=Df$，直接对系数求导得
$$
 \partial_{p_\ell}a^{ij}
   =-\frac{\delta_{i\ell}p_j+p_i\delta_{j\ell}}{1+|p|^2}
       +\frac{2p_ip_jp_\ell}{(1+|p|^2)^2}.
$$
与 $f_{ij}$ 缩并可得
$$
 B^\ell=-\frac{2(D^2f\,p)_\ell}{1+|p|^2}
        +\frac{2p_\ell(p^\top D^2f\,p)}{(1+|p|^2)^2}.
$$
在 $p=0$ 的点有 $B=0,\ a=I$，而 (84.7) 右端为 $-2\sum_{i,k}(\partial_i w_k)^2=-2|D^2 f|^2$。因此在一阶偏导全部消失的点，梯度平方的演化仍取决于 Hessian 的平方范数。

</div>

<div data-mb-solution="ch84-ex03-answer" data-mb-for="ch84-ex03">

**练习 84.3 解。** 由 (84.8) 的最小值界，$f(x,t)-\tilde f(x,t)\ge\min(f_0-\tilde f_0)\ge c$。任意常数 $C$ 本身作为函数都是静止解；取初始最大和最小高度为两个常数，比较给最大高度不增及最小高度不减。从任一共同光滑时刻重新开始同样成立，因此振幅不增加。两个图像在同一水平坐标的竖直分离并非所有参数点之间的 Euclidean 距离。例如在水平直线上两条平行斜线 $f(x)=Mx+c,\ \tilde f(x)=Mx$ 的竖直间隔为 $c$，最短环境距离却为 $c/\sqrt{1+M^2}$；尽管这是非周期的局部几何示例，已显示不能把竖直差直接当成环境距离。

在周期范畴也可验证此区别。例如取水平圆周长度 $2\pi$，初始两图像 $\tilde f(x)=M\sin x$ 与 $f(x)=M\sin x+c$，$M>c>0$。同一水平位置的竖直差恒为 $c$，但 $\tilde f(0)=0=f(-\arcsin(c/M))$；因此两图之间距离至多为 $\arcsin(c/M)$，随 $M\to\infty$ 趋于零。这是周期初值的几何例子，不要求这两条正弦图像为静止解。若另知其中一个高度函数的 Lipschitz 常数不超过 $M_0$，则用水平距离 $d$ 与竖直距离 $v$ 的关系 $c\le v+M_0d\le\sqrt{1+M_0^2}\sqrt{v^2+d^2}$，可恢复两图最短距离的下界 $c/\sqrt{1+M_0^2}$。

</div>

<div data-mb-solution="ch84-ex04-answer" data-mb-for="ch84-ex04">

**练习 84.4 解。** 一维方程为 $f_t=w_x/(1+w^2)=\partial_x(\arctan w)$，故周期积分为零，平均高度守恒。对 $x$ 求导，$w_t=\partial_x(w_x/(1+w^2))$，于是
$$
 \frac d{dt}\int_0^\ell w^2dx
    =2\int_0^\ell w\,\partial_x\left(\frac{w_x}{1+w^2}\right)dx
    =-2\int_0^\ell \frac{w_x^2}{1+w^2}dx.
$$
$w=f_x$ 的全周期平均为零；若它不恒零，则连续性保有一个零点 $x_0$。沿长度不超过 $\ell$ 的周期弧从 $x_0$ 积分，Cauchy–Schwarz 给 $|w(x)|^2\le\ell\int_0^\ell w_x^2dx$，再积分得 $\int w^2\le\ell^2\int w_x^2$。若 $w=0$ 恒成立，该界也成立。由 (84.5)，所有光滑时刻 $|w|\le M_0$。令 $E=\int w^2$，从前式得 $E'\le-2E/((1+M_0^2)\ell^2)$，乘以相应正指数因子后其导数非正，即得要求的指数上界。

由于上述估计在任意光滑时间段内成立，指数衰减也可从任意时刻 $t_0$ 重新开始（用同一初始梯度上界 $M_0$）。若 $M_0=0$，则 $w\equiv0$，不等式两端皆为零。

</div>

<div data-mb-solution="ch84-ex05-answer" data-mb-for="ch84-ex05">

**练习 84.5 解。** 方程 (84.3) 在水平平移下不变，故 $f_h(x,t)=f(x+h,t)$ 与 $f(x,t)$ 同是周期光滑解。由 (84.8) 得
$$
 \sup_x|f_h(x,t)-f(x,t)|\le\sup_x|f_0(x+h)-f_0(x)|.
$$
令 $h=\epsilon\xi$，$|\xi|=1$。利用初值沿水平直线弧的积分，右端不超过 $\epsilon M_0$。对每个 $x$ 除以 $\epsilon>0$ 并令 $\epsilon\downarrow0$，得 $|\xi\cdot Df(x,t)|\le M_0$。对所有单位 $\xi$ 取上确界即得 $|Df(x,t)|\le M_0$。该证明仅依赖平移不变性及比较原理。

</div>

## 第八十五章

<div data-mb-solution="ch85-ex01-answer" data-mb-for="ch85-ex01">

**练习 85.1 解。** 半径为 $R_t=\sqrt{R^2-2mt}$、$r_t=\sqrt{r^2-2mt}$。任意球面点的距离由反三角不等式至少为 $R_t-r_t$，同一径向方向的点对取等。因此 $d(t)=R_t-r_t$，从而
$$
 d'= -\frac m{R_t}+\frac m{r_t}
      =\frac{m(R_t-r_t)}{R_t r_t}>0
$$
在 $0\le t<r^2/(2m)$ 上成立。我们比较的是两个球面而不是球体；若把二者视为闭球体，则小球体始终包含于大球体，集合距离本来就是零。

</div>

<div data-mb-solution="ch85-ex02-answer" data-mb-for="ch85-ex02">

**练习 85.2 解。** 若初始 $L>R+r$，两半径减少使 $L>R_t+r_t$ 保持，故沿中心连线取相对的最近点得 $d=L-R_t-r_t$；任意点对的距离也由三角不等式不小于它。导数 $d'=m/R_t+m/r_t>0$。若初始 $R>L+r$，则 $R>r$ 且 $R_t>r_t$，差值 $R_t-r_t$ 的导数为 $m/r_t-m/R_t>0$，所以 $R_t>L+r_t$ 一直成立。任意小球面点到大球面中心距离至多 $L+r_t$；沿从大球中心到小球中心并继续向外的射线，两球面间距最小为 $d=R_t-L-r_t$，故同样严格增大。这里都只在两个半径保持正的共同时间内计算。

</div>

<div data-mb-solution="ch85-ex03-answer" data-mb-for="ch85-ex03">

**练习 85.3 解。** 固定 $e$，函数 $u=\langle e,F_t\rangle-c$ 满足 $(\partial_t-\Delta_{g_t})u=0$（练习 80.2）。若初始全部 $u>0$，则任一时刻最小值不下降且仍正，便等于当前曲面像到该平面的距离；若初始全部 $u<0$，则考虑 $-u$ 得同样结论。对任意开始时刻重复最小值原理即得距离随时间不减。这一论证只对紧的参数域求极值，不需要将非紧平面放进积参数域。

</div>

<div data-mb-solution="ch85-ex04-answer" data-mb-for="ch85-ex04">

**练习 85.4 解。** 写 $r(t)=\sqrt{R^2-2t}$，两平面的交线仍为 $x$ 轴。两圆在这条线上分别给出集合 $\{-r(t),r(t)\}$ 与 $\{a-r(t),a+r(t)\}$。由于 $a>0$，唯一可能相等的组合是 $r(t)=a-r(t)$（其余相等分别要求 $a=0$ 或 $a=-2r(t)$）。初始 $a<2R$，故并不相交。首次相交当且仅当 $r(t)=a/2$，所以
$$
 t_c=\frac{R^2-a^2/4}{2}.
$$
由 $0<a<2R$，严格有 $0<t_c<R^2/2$，两半径都等于 $a/2>0$，故首个接触并非由某一圆自身退化导致。

在接触位置 $(a/2,0,0)$，两曲线切线分别平行于 $y$ 轴与 $z$ 轴。由于公共点仅能在两平面交线上出现，除 $t_c$ 外，两个圆在共同光滑区间内均分离。

</div>

<div data-mb-solution="ch85-ex05-answer" data-mb-for="ch85-ex05">

**练习 85.5 解。** 写 $Z=F_t(x)-G_t(y)$。在积度量的空间 Laplace 下，
$$
 \Delta_{M\times N}\phi
    =2(m+n)+2\langle Z,\boldsymbol{\mathcal H}^F-
                                        \boldsymbol{\mathcal H}^G\rangle,
 \qquad
 \partial_t\phi=2\langle Z,\boldsymbol{\mathcal H}^F-
                                        \boldsymbol{\mathcal H}^G\rangle .
$$
因此 $(\partial_t-\Delta_{M\times N})(\phi+2(m+n)t)=0$。积域紧闭，最小值原理给
$$
 d(t)^2\ge d(0)^2-2(m+n)t .
$$
由距离平方非负，可将右端取与零的最大值。该下界仅限制可能发生接触的最早时间。在第85.5节中，$m=n=1$；初始可取 $F_0$ 的点 $(2,0,0)$ 与 $G_0$ 的点 $(0,0,0)$，故 $d(0)^2\le4$，在 $t=3/2$ 时右端不超过 $4-6<0$，因而不存在矛盾。同维超曲面的同步切向变分进一步使相对速度项消失，所得估计可排除距离减小。

将任意已有时刻 $t_0$ 作为初始时刻，可得 $d(t)^2\ge\max(0,d(t_0)^2-2(m+n)(t-t_0))$。该下界并不保证距离在正值范围内单调。

</div>

## 第八十六章

<div data-mb-solution="ch86-ex01-answer" data-mb-for="ch86-ex01">

**练习 86.1 解。** 对 $R_0=-A<0$，由 (86.6)、(86.7) 得
$$
 R(x,t)\ge-\frac{A}{1+2At/n},\qquad
 V(t)\le V(0)(1+2At/n)^{n/2}.
$$
若解能长期存在，标量曲率的这个下界以 $-n/(2t)$ 的主阶趋向零，因此 $\liminf_{t\to\infty}\min_M R(t)\ge0$，同时 $V(t)=O(t^{n/2})$。但下界并不是绝对值界，不能排除标量曲率上方的很大正值。在维数大于二时，标量曲率本身又只是截面曲率的迹，不足以恢复各截面。即使在二维，这个负下界仍不能控制正曲率的大小，故不能推出全部截面曲率趋零。

例如在 $n\ge4$ 时，标量曲率为零仍可能有正负截面曲率相互抵消；后一题给出异号 Einstein 因子的具体初始度量数据。这反驳由标量下界单独推出截面收敛，并不假定后一积模型有无限存在时间。

</div>

<div data-mb-solution="ch86-ex02-answer" data-mb-for="ch86-ex02">

**练习 86.2 解。** 两因子倍率分别为 $1-2t$ 和 $1+2t$，在 $0\le t<1/2$ 上均正。由积公式，
$$
 R(t)=\frac2{1-2t}-\frac2{1+2t}=\frac{8t}{1-4t^2},
 \qquad R(0)=0,\quad R'(0)=8.
$$
两因子体积各乘自己的倍率（因为各维数为二），故 $V(t)/V(0)=(1-2t)(1+2t)=1-4t^2$。又初始 Ricci 算子的特征值为两个 $1$ 与两个 $-1$，所以 $|\operatorname{Ric}|^2=4$ 而迹为零。初始曲率演化的反应项 $2|\operatorname{Ric}|^2=8$ 正好吻合上述导数。这个例子可取单位圆球与常曲率 $-1$ 的闭双曲曲面，两个因子的 Ricci 仍各自非零。

</div>

<div data-mb-solution="ch86-ex03-answer" data-mb-for="ch86-ex03">

**练习 86.3 解。** 对 Einstein 度量 $\operatorname{Ric}_{g_0}=\lambda g_0$，有 $R=r=n\lambda$。在 (86.8) 中右端为 $-2\lambda g_0+2\lambda g_0=0$，故静止的 $g_0$ 本身是归一化解。原始缩放解的体积为 $(1-2\lambda t)^{n/2}V(0)$，因此归一化因子 $c(t)=(1-2\lambda t)^{-1}$，乘原始度量回到 $g_0$。新时间为
$$
 s(t)=
 \begin{cases}
  -\dfrac1{2\lambda}\log(1-2\lambda t),& \lambda\ne0,\\
  t,&\lambda=0 .
 \end{cases}
$$
它在所有原始倍率为正的区间严格增加。对正 $\lambda$，有限的缩放消失时间在归一化坐标中对应 $s\to+\infty$。

</div>

<div data-mb-solution="ch86-ex04-answer" data-mb-for="ch86-ex04">

**练习 86.4 解。** 若该时刻标量曲率为常数，则 $\widehat R=\widehat r$，(86.10) 的方差项为零，故 $\widehat r'=2\langle|\operatorname{Ric}^\circ|^2\rangle\ge0$。等号当且仅当 $\operatorname{Ric}^\circ=0$ 处处成立，因为被积函数连续非负且非空开集体积为正；亦即该时刻度量满足 $\operatorname{Ric}=(\widehat r/n)\widehat g$。此计算不保证后续时刻标量曲率仍为空间常数，例如 (86.9) 中 $|\operatorname{Ric}|^2$ 未必为空间常数。当维数大于二时，(86.10) 的方差项系数为负，一般情形中两项符号相反。

</div>

<div data-mb-solution="ch86-ex05-answer" data-mb-for="ch86-ex05">

**练习 86.5 解。** 记 $y(t)=R_0/(1-2R_0t/n)$。取等时因 $V'/V=-r$，比较式的证明给
$$
 0=\log\frac{V(0)(1-2R_0t_1/n)^{n/2}}{V(t_1)}
           =\int_0^{t_1}(r-y)\,dt .
$$
$R\ge y$ 保证 $r-y\ge0$。由连续性，$r=y$ 在整个时间段成立。于是对每个固定时刻，非负连续函数 $R-y$ 的积分为零，故 $R=y$ 处处成立。现在 $\Delta R=0$，用 (86.2) 和 $y'=2y^2/n$ 得 $|\operatorname{Ric}|^2=R^2/n$。这是 Ricci 算子的特征值 Cauchy–Schwarz 等号，故 $\operatorname{Ric}=(R/n)g$。因此 $g_t=-(2/n)y(t)g$，以 $g(0)=g_0$ 积分便得 $g(t)=(1-2R_0t/n)g_0$。体积精确取等迫使整个已有时间段走 Einstein 缩放模型。

反向亦成立：若初始 Einstein 常数为 $R_0/n$ 并取上述精确缩放流，则由体积缩放公式在每一光滑时刻取得等号。

</div>

## 第八十七章

<div data-mb-solution="ch87-ex01-answer" data-mb-for="ch87-ex01">

**练习 87.1 解。** (87.1) 积分给 $A(t)=A_0-4\pi\chi t$。若 $\chi>0$，在紧闭曲面的光滑正定度量上面积必须正，所以不能光滑延伸至 $A_0/(4\pi\chi)$ 或更晚。半径 $r$ 的圆球初始面积 $4\pi r^2$、Euler 示性数 $2$，故时间上界为 $r^2/2$。它的 Ricci 张量为 $g_0/r^2$，第八十六章 Einstein 模型给 $g(t)=(1-2t/r^2)g_0$，恰在 $r^2/2$ 退化。这里计算的是内在度量 Ricci 流，不是直接调用嵌入球面的平均曲率流。

</div>

<div data-mb-solution="ch87-ex02-answer" data-mb-for="ch87-ex02">

**练习 87.2 解。** 令 $g=e^{2u}g_0$。在变分 $u+\epsilon v$ 下，
$$
 \delta E=2\int_M(-\Delta_0u+K_0)v\,dA_0=2\int_M Kv\,dA_g,\qquad
 \delta A=2\int_M v\,dA_g.
$$
面积约束的切方向为 $\int v\,dA_g=0$。这些方向确实均可由严格保持面积的变分实现：把 $u+\epsilon v$ 加上空间常数
$$
 c(\epsilon)=\frac12\log\frac{A}{\int_M e^{2(u+\epsilon v)}dA_0}.
$$
则 $c(0)=0$ 且 $c'(0)=-A^{-1}\int v\,dA_g=0$。若 $K$ 空间常值，显然能量对所有约束方向导数为零；反之取 $v=K-\bar K$，有 $\delta A=0$，且 $\delta E=2\int(K-\bar K)^2dA_g$，故驻点意味着此积分为零，曲率处处为常数 $\bar K$。

精确面积保持修正以基准度量 $g=e^{2u}g_0$ 的面积为 $A$ 为前提；其导数为零正依赖一阶切空间约束。驻点条件由全部零均值光滑试验函数刻画，不预设能量极小点存在。

</div>

<div data-mb-solution="ch87-ex03-answer" data-mb-for="ch87-ex03">

**练习 87.3 解。** 写 $d=a/b-1$、$y=a/(1+de^{-2at})$，分母不小于 $\min(1,a/b)>0$。初值 $y(0)=a/(1+d)=b$，且
$$
 y'=\frac{2a^2de^{-2at}}{(1+de^{-2at})^2}=2y(a-y).
$$
若 $b<a$，$d>0$，故 $y$ 递增且不超过 $a$；若 $b>a$，$d<0$，故 $y$ 递减且不低于 $a$。若 $b=a$，恒为 $a$。由 (87.9)，
$$
 0<\min(k_-,a)\le -K(x,t)\le\max(k_+,a)<\infty .
$$
在本章条件下 $a$ 是初始 $-K_0$ 的面积平均值，所以 $k_-\le a\le k_+$，这个界又可化为 $k_-\le-K\le k_+$。

两幅值比较解分别从 $k_-$ 单调趋向 $a$ 与从 $k_+$ 单调趋向 $a$（相等时恒定），故比较区间随时间收缩至 $a$。

</div>

<div data-mb-solution="ch87-ex04-answer" data-mb-for="ch87-ex04">

**练习 87.4 解。** 若 $\bar K=-a<0$ 且 $K_0=\bar K$，则 $k_-=k_+=a$，而 (87.8) 给 $y_a=a$ 恒成立。由 (87.9)，$K=\bar K$ 始终，于是由 (87.2) $g_t=0$。若 $\bar K=0$ 且 $K_0=0$，由 (87.6) 有 $(\partial_t-\Delta_g)K=2K^2=(2K)K$。在任意紧光滑时间段取 $C>\sup(2K)$，对 $e^{-Ct}K$ 同时使用正最大值和负最小值反证：零初值得到该函数既不正也不负。故 $K=0$，归一化方程仍给 $g_t=0$。两个论证都没有调用归一化流的存在唯一性定理。

</div>

<div data-mb-solution="ch87-ex05-answer" data-mb-for="ch87-ex05">

**练习 87.5 解。** 由 (87.10) 记固定的常数为 $C$，面积固定为 $A$，则对任意 $T\ge0$，
$$
 \int_T^\infty\int_M(K-\bar K)^2dA_{g(t)}\,dt
 \le AC^2\int_T^\infty e^{-4at}dt
 =\frac{AC^2}{4a}e^{-4aT}.
$$
取 $T=0$ 得所需的全时间积分估计。在有限时间段上积分 (87.5)，得 $E(u(0))-E(u(t))=2\int_0^t\int(K-\bar K)^2$。故沿给定长期光滑流，能量具有有限极限 $E_\infty$，且 $0\le E(u(T))-E_\infty\le AC^2 e^{-4aT}/(2a)$。该积分结论不依赖 $u(t)$ 在梯度范数中的收敛；若要将 $E_\infty$ 识别为极限共形函数的经典能量值，则须进一步验证相应正则性。

若进一步调用第87.4节所述椭圆正则性估计，$u(t)\to u_\infty$ 于 $W^{2,p}$，取 $p=2$ 即得梯度 $L^2$ 收敛，同时线性项由一致收敛通过极限，因而 $E_\infty=E(u_\infty)$。原题的方差积分估计并不依赖这一额外定理。

</div>

## 第八十八章

<div data-mb-solution="ch88-ex01-answer" data-mb-for="ch88-ex01">

**练习 88.1 解。** 写 $c=|\xi|^2>0$。在 $\xi=|\xi|e^1$ 的标架里，$\sigma_\xi h_{ab}=-c h_{ab}$（$a,b>1$），而 $\sigma_\xi h_{1a}=0$ 和 $\sigma_\xi h_{11}=-c\sum_{a>1}h_{aa}$。所以核由任意 $h_{11},h_{1a}$ 组成，维数 $n$。像中任意张量 $k$ 必满足 $k_{1a}=0$、$k_{11}=\sum_{a>1}k_{aa}$，且它的横向对称块 $k_{ab}$ 可以任意选取（对应 $h_{ab}=-k_{ab}/c$）。故像维数 $n(n-1)/2$，与核的公共部分只有零；维数和为所有对称张量空间的维数 $n(n+1)/2$，所以二者直和为全空间。将主符号再作用于这样的 $k$，各分量恰成 $-c k_{ij}$。因此特征值为 $0$（重数 $n$）和 $-c$（重数 $n(n-1)/2$）；这里的直和不意味着该主符号一定在任意选择的张量内积下都是自伴的。

例如 $n=2$，取 $\xi=e^1$，核方向 $h=\operatorname{diag}(1,0)$ 与像方向 $k=\operatorname{diag}(1,1)$ 在 $g$ 诱导的张量内积中内积为一，因此这两个子空间并非正交，原主符号在该内积中不自伴。

</div>

<div data-mb-solution="ch88-ex02-answer" data-mb-for="ch88-ex02">

**练习 88.2 解。** 对 $h=fg$，因 $\nabla g=0$，$\Delta h=(\Delta f)g$，$\operatorname{tr}h=n f$，$\nabla^k h_{kj}=\nabla_j f$。代入得到
$$
 D\mathscr P_g(fg)\equiv(\Delta f)g+(n-2)\nabla^2 f.
$$
在 $n=2$，最后项消失，纯共形方向确实有标量 Laplace 的主部；这与二维 Ricci 曲率本来就是 $K g$ 以及第八十七章的方程一致。高维中 Hessian 项一般不是度量的倍数，故共形方向未必在整个方程下保持。此外，即便二维的共形方向可以单独处理，(88.3) 仍展示了全体对称张量空间的坐标退化方向。

</div>

<div data-mb-solution="ch88-ex03-answer" data-mb-for="ch88-ex03">

**练习 88.3 解。** 拉回导数公式给
$$
 \partial_t(\phi_t^*g_t)=\phi_t^*(\partial_tg_t+\mathcal L_{Y_t}g_t)
                       =-2\operatorname{Ric}_{\phi_t^*g_t}
                                    +\phi_t^*(\mathcal L_{Y_t}g_t).
$$
因 $\phi_t$ 是微分同胚，$\phi_t^*$ 对张量的作用可逆，所以拉回族仍满足纯 Ricci 流当且仅当 $\mathcal L_{Y_t}g_t=0$ 在每个时刻成立，即生成向量场是该时刻度量的 Killing 向量场。时间不变的 $\phi$ 对应 $Y=0$，当然满足此条件；任意时间依赖坐标则未必。

</div>

<div data-mb-solution="ch88-ex04-answer" data-mb-for="ch88-ex04">

**练习 88.4 解。** 记原 Ricci 右端主符号为 $P_\xi$，正 Lie 项主符号为 $L_\xi$。由 (88.6)，$P_\xi+L_\xi=-|\xi|^2 I$。在纯坐标方向 $h$ 上，(88.3) 给 $P_\xi h=0$，故 $L_\xi h=-|\xi|^2h$。改用负 Lie 项时，主符号在该方向变为 $(P_\xi-L_\xi)h=+|\xi|^2h$，为反扩散方向，不能保持原严格抛物结构。若改变向量场的符号约定，则须同时调整方程中的 Lie 项及拉回流方向。

</div>

<div data-mb-solution="ch88-ex05-answer" data-mb-for="ch88-ex05">

**练习 88.5 解。** $\varphi'=1+\epsilon\cos x_1>0$，且 $\varphi(x_1+2\pi)=\varphi(x_1)+2\pi$，因此它诱导圆周上保持方向的光滑微分同胚。给环面的第一坐标应用该映射，所得 $g$ 是 $\bar g$ 的拉回，故为平坦度量，$\operatorname{Ric}=0$。静止族 $g_t=g$ 满足原 Ricci 流。标准周期坐标中 $\bar\Gamma=0$，而 $g$ 的唯一可能非零 Christoffel 系数为 $\Gamma(g)^1_{11}=\varphi''/\varphi'$，所以
$$
 W^1=g^{11}\Gamma^1_{11}=\frac{\varphi''}{(\varphi')^3},
 \qquad W^j=0\ (j>1).
$$
Lie 导数的 $11$ 分量为 $W^1\partial_1 g_{11}+2g_{11}\partial_1W^1$，即
$$
 (\mathcal L_Wg)_{11}
      =\frac{2\varphi'''}{\varphi'}
                 -\frac{4(\varphi'')^2}{(\varphi')^2}.
$$
在 $x_1=0$，$\varphi''=0,\ \varphi'''=-\epsilon,\ \varphi'=1+\epsilon$，因此该分量为 $-2\epsilon/(1+\epsilon)\ne0$。修正方程右端在这一点非零，这体现了修正流可以沿非静止坐标变化，而数学上的平直几何并不因它发生内在曲率变化。

这里仅验证修正方程在给定初始度量处的速度非零。若进一步给定光滑修正解，第88.4节的构造可消去 Lie 项；此例未构造该修正流的时间解。

</div>

## 第八十九章

<div data-mb-solution="ch89-ex01-answer" data-mb-for="ch89-ex01">

**练习 89.1 解。** 在正交标架中 $g_{k\ell}=\delta_{k\ell}$，故
$$
 \mathcal C_g(g)(X,Y)=\sum_k\langle R^M(X,e_k)e_k,Y\rangle
                    =\operatorname{Ric}(X,Y).
$$
由前两输入与最后两输出的反对称性，$\sum_i\langle R^M(e_i,e_k)e_\ell,e_i\rangle=\operatorname{Ric}(e_k,e_\ell)$，故 $\operatorname{tr}_g\mathcal C_g(T)=\sum_{k,\ell}T_{k\ell}\operatorname{Ric}_{k\ell}=\langle T,\operatorname{Ric}\rangle$。若环境常曲率 $\kappa$，则
$$
 R^M(X,e_k)e_\ell
  =\kappa(g(e_k,e_\ell)X-g(X,e_\ell)e_k).
$$
与 $T_{k\ell}$ 缩并立即得 $\mathcal C_g(T)=\kappa((\operatorname{tr}_gT)g-T)$，当 $T=g$ 时成为 $(n-1)\kappa g$。

</div>

<div data-mb-solution="ch89-ex02-answer" data-mb-for="ch89-ex02">

**练习 89.2 解。** 二维 $P=Kg$，在固定时刻联络度量相容，$\Delta P=(\Delta K)g$，并有 $P^2=K^2g$ 及 $\mathcal C_g(P)=K\operatorname{Ric}=K^2g$，两反应项在 (89.3) 相消。另一方面 $\partial_tP=K_t g+K\partial_tg=(K_t-2K^2)g$，故 $K_t=\Delta K+2K^2$。再取 $S=2K^2$，$\langle P,\mathcal C_g(P)\rangle=2K^3$，而 $\nabla P=dK\otimes g$，范数平方为 $2|\nabla K|^2$。于是 (89.5) 给
$$
 (\partial_t-\Delta)S=8K^3-4|\nabla K|^2.
$$
若直接用 $S=2K^2$ 及 $K$ 的标量方程，乘积公式给 $4K(2K^2)-4|\nabla K|^2$，与上式一致。

</div>

<div data-mb-solution="ch89-ex03-answer" data-mb-for="ch89-ex03">

**练习 89.3 解。** 在每一点的正交标架中，把 $\mathcal C_g(P)_{ij}$ 写成完整曲率分量与 $P_{k\ell}$ 的缩并，对 $k,\ell$ 作 Cauchy–Schwarz 再对 $i,j$ 求和，给 $|\mathcal C_g(P)|\le|\operatorname{Rm}|\,|P|$。于是 (89.5) 推出
$$
 (\partial_t-\Delta)S\le4|\operatorname{Rm}|S.
$$
任意紧时间段上的完整曲率都有有限上界 $C$，令 $U=e^{-(4C+1)t}S$，则 $U\ge0$ 且 $(\partial_t-\Delta)U\le-U$。初值 $U=0$，若后来有正值，就在紧时空域的正时间取得正最大值，左端非负而右端为负，矛盾。因此 $S=0$ 保持，亦即 $\operatorname{Ric}=0$ 始终。事实上这使 $g_t=0$，在已有时间区间内度量为静止。这个证明没有假定 Ricci 平坦等价于 Riemann 曲率平坦。

上界 $C$ 来自给定光滑紧闭流在固定紧时间区间内的完整曲率范数，并非由 Ricci 平坦初值推出完整曲率为零；故也适用于高维可能不平坦的 Ricci 平坦度量。

</div>

<div data-mb-solution="ch89-ex04-answer" data-mb-for="ch89-ex04">

**练习 89.4 解。** 使用 (89.7)，
$$
 K_{12}=-\tfrac12,\qquad K_{13}=\tfrac32,\qquad K_{23}=\tfrac52.
$$
故
$$
 \begin{aligned}
 2\mathcal C_g(P)_{11}&=2(-2/2+3\cdot4/2)=10,\\
 2\mathcal C_g(P)_{22}&=2(-1/2+5\cdot4/2)=19,\\
 2\mathcal C_g(P)_{33}&=2(3/2+5\cdot2/2)=13 .
 \end{aligned}
$$
三项之和 $42$ 正是 $2(1^2+2^2+4^2)$，与标量反应项相符。虽然 Ricci 的三个特征值均为正，(89.7) 的 $K_{12}$ 仍为负，因此正 Ricci 曲率的点态代数条件不能推出正截面曲率。这里给出的是点态曲率数据，不涉及构造具有这些全局恒定 Ricci 特征值的度量。

</div>

<div data-mb-solution="ch89-ex05-answer" data-mb-for="ch89-ex05">

**练习 89.5 解。** 零方向与其余两个方向的截面曲率为 $K_{12}=(b-c)/2$、$K_{13}=(c-b)/2$，故零方向的反应 $2\mathcal C_g(P)_{11}=(b-c)b+(c-b)c=(b-c)^2$，当且仅当 $b=c$ 取等。取积度量 $S^2(r)\times\mathbb R$，以直线切向为第一个方向，积联络让混合截面曲率为零，球面截面曲率为 $1/r^2$，所以 Ricci 特征值为 $(0,1/r^2,1/r^2)$；零方向反应为零，但 Ricci 张量另外两个特征值严格正。故零方向反应取等不等于全张量平坦。

</div>

## 第九十章

<div data-mb-solution="ch90-ex01-answer" data-mb-for="ch90-ex01">

**练习 90.1 解。** 在固定时刻的法正交标架下，记 $\nabla_i=\nabla_{e_i}$，对标量 $u=U(V,V)$ 求二阶导数并缩并，因 $U$ 对称有
$$
 \Delta u=(\Delta U)(V,V)
        +4\sum_i(\nabla_i U)(\nabla_i V,V)
        +2U(\Delta V,V)+2\sum_i U(\nabla_i V,\nabla_i V).
$$
而 $\partial_tu=(\partial_t U)(V,V)+2U(\partial_tV,V)$。首次零方向处 $\nabla V=0$，且 $U(v,\cdot)=0$，所以所有含 $\nabla_i V$、$\Delta V$ 及 $\partial_tV$ 的项均消失，恰得 (90.1)。因此不需要额外为局部延拓控制二阶导数；半正定张量的零方向消掉了相应项。

</div>

<div data-mb-solution="ch90-ex02-answer" data-mb-for="ch90-ex02">

**练习 90.2 解。** 取 (90.2) 的迹，$R\ge3p_0/(1-2p_0t)$。由 (86.2) 和体积积分，$V'/V=-r\le-3p_0/(1-2p_0t)$，因此在已有光滑且分母为正的时间段，
$$
 \log(V(t)/V(0))\le\tfrac32\log(1-2p_0t).
$$
指数化得到所求。初始 $R_0=3p_0$ 时恰与 (86.7) 所给的体积上界一致。但 (90.2) 的原始结论更强，要求每个 Ricci 特征值均有下界，而 (86.6) 仅控制特征值之和。

若初始标量曲率的最小值严格大于 $3p_0$，则 (86.7) 可利用更强的标量下界得到更小的体积上界，这不改变 (90.2) 对逐特征值控制的独立价值。

</div>

<div data-mb-solution="ch90-ex03-answer" data-mb-for="ch90-ex03">

**练习 90.3 解。** 二维球面的初始度量是 Einstein，Ricci 常数为 $1/r_0^2$，故按第八十六章的缩放式，$r(t)^2=r_0^2-2t$。一维圆周的内在曲率恒为零，Ricci 流保持其尺度 $L$。积联络使全度量的 Ricci 算子特征值为两个 $1/r(t)^2$ 与一个 $0$，所以 $P\ge0$ 一直成立，但是圆周方向始终没有严格正 Ricci 曲率，因而不存在任意 $p_0>0$ 的全局严格下界。这个非全平坦的紧闭积模型说明严格正的初值假设不能由半正定自动替代。

</div>

<div data-mb-solution="ch90-ex04-answer" data-mb-for="ch90-ex04">

**练习 90.4 解。** 若 $\lambda_1=\alpha R$、$\lambda_2=b,\lambda_3=c$，则 $2\mathcal C_g(P)_{11}=\alpha R(b+c)+(b-c)^2$。减去 $2\alpha S=2\alpha(\alpha^2R^2+b^2+c^2)$，利用 $b+c=(1-\alpha)R$，
$$
 \begin{aligned}
 2\mathcal C_g(P)_{11}-2\alpha S
  &=\big[\alpha(1-\alpha)-2\alpha^3-\alpha(1-\alpha)^2\big]R^2
                         +(1-\alpha)(b-c)^2\\
  &=\alpha^2(1-3\alpha)R^2+(1-\alpha)(b-c)^2.
 \end{aligned}
$$
当 $0<\alpha<1/3,\ R>0$ 时，第一项严格为正。然而初始夹挤允许某点满足 $\lambda_1/R=\alpha$，此时任何固定的更大比例 $\alpha'>\alpha$ 均不满足初始条件；由该点的演化连续性，充分短时间内仍有 $\lambda_1/R<\alpha'$。若要得到随时间改善的定量比例，须进一步结合偏微分方程中的扩散及正曲率尺度，而不能仅利用固定边界的反应符号。

</div>

<div data-mb-solution="ch90-ex05-answer" data-mb-for="ch90-ex05">

**练习 90.5 解。** 初始紧闭且 $R>0$，故 (86.6) 保证在所有已有光滑时刻 $R>0$，可以除以它。由 (90.3) 对每个 $i$ 有 $\lambda_i\ge\alpha R$；又从 $\sum_i\lambda_i=R$ 得 $\lambda_i\le(1-2\alpha)R$，所以
$$
 \alpha R\le\lambda_i\le(1-2\alpha)R,\qquad
 \frac{\lambda_{\max}}{\lambda_{\min}}\le\frac{1-2\alpha}{\alpha}.
$$
这确实是与时间无关的比值上界，但因 $\alpha<1/3$ 右端严格大于一。例如列表 $(\alpha R,\alpha R,(1-2\alpha)R)$ 对任何 $R>0$ 都符合该点态夹逼且比值恰为上界。它只是说明代数条件允许各向异性的度量数据，并不声称存在永远取这个列表的 Ricci 流；比值趋一需要额外的演化改进信息。

同时由 $K_{ij}=(R-2\lambda_k)/2$ 得 $K_{ij}\ge(4\alpha-1)R/2$。因此在 $\alpha>1/4$ 时正比例夹挤已保证正截面曲率，但仍不能由此推出比值趋一。

</div>

## 第九十一章

<div data-mb-solution="ch91-ex01-answer" data-mb-for="ch91-ex01">

**练习 91.1 解。** Ricci 特征值为 $b+c,a+c,a+b$，所以
$$
 R=2(a+b+c),\qquad
 |P|^2=(b+c)^2+(a+c)^2+(a+b)^2
      =2(a^2+b^2+c^2+ab+bc+ca).
$$
由 $\operatorname{tr}E=R/2$，取 (91.2) 的迹，得到
$$
 (\partial_t-\Delta)R
  =4\big[\operatorname{tr}(E^2)+\operatorname{tr}(\operatorname{adj}E)\big]
  =4(a^2+b^2+c^2+ab+bc+ca)=2|P|^2.
$$
这与 (86.2) 的标量反应系数一致；取的是混合算子的自然迹，故无须额外计入逆度量的时间导数。

</div>

<div data-mb-solution="ch91-ex02-answer" data-mb-for="ch91-ex02">

**练习 91.2 解。** 若最大 Ricci 特征值为 $\lambda_3$ 且 $\lambda_3>\lambda_1+\lambda_2$，由 (89.7)，$K_{12}=(\lambda_1+\lambda_2-\lambda_3)/2<0$，尽管三特征值均正。以 $a,b,c$ 为三个主截面曲率，全截面非负当且仅当 $a\ge0,b\ge0,c\ge0$；Ricci 非负当且仅当 $b+c\ge0,a+c\ge0,a+b\ge0$。前者推出后者，反方向不成立，例如 $(a,b,c)=(-1,2,2)$ 的 Ricci 特征值为 $(4,1,1)$ 全正，而第一个主截面为负。这里是曲率算子空间里的两个线性不等式锥的代数比较，不要求构造这些点态值在全流形上恒定的模型。

</div>

<div data-mb-solution="ch91-ex03-answer" data-mb-for="ch91-ex03">

**练习 91.3 解。** 初始圆球半径 $r_0=1/\sqrt{\kappa_0}$，度量为 $g_0=r_0^2g_{\mathrm{unit}}$，Ricci 张量为 $2g_{\mathrm{unit}}$。令 $g(t)=r(t)^2g_{\mathrm{unit}}$，Ricci 流要求 $(r^2)'g_{\mathrm{unit}}=-4g_{\mathrm{unit}}$，故 $r^2=r_0^2-4t$。当 $r^2>0$，所有截面曲率等于
$$
 K(t)=\frac1{r_0^2-4t}=\frac{\kappa_0}{1-4\kappa_0t}.
$$
它处处实现 (91.4) 的等号。至 $t=r_0^2/4=1/(4\kappa_0)$，度量退化且曲率发散，因此此模型严格实现光滑时间上界；在单位三球上时间为 $1/4$。

</div>

<div data-mb-solution="ch91-ex04-answer" data-mb-for="ch91-ex04">

**练习 91.4 解。** 从 $a,b\ge c>0$，(91.5) 给 $c'=2(c^2+ab)\ge4c^2$，故 $(1/c)'=-c'/c^2\le-4$。积分后，在 $t<1/(4c_0)$ 的存在区间，
$$
 \frac1{c(t)}\le\frac1{c_0}-4t,\qquad
 c(t)\ge\frac{c_0}{1-4c_0t}.
$$
若在该上界时仍为有限光滑正数，则与前式矛盾。由 (91.6)，$a(t)/c(t)\le a_0/c_0$，且在 $a>c$ 时导数严格负。这些估计针对纯反应系统，并不能仅凭 (91.2) 中相同的反应项直接推广至含张量扩散的空间变化曲率场。

由第91.5节的进一步积分，还得 $a/c-1\le(a_0/c_0-1)\sqrt{1-4c_0t}$，仅在实际存在区间内有效。比较时间的上界不保证正反应系统能够存在到这一时间。

</div>

<div data-mb-solution="ch91-ex05-answer" data-mb-for="ch91-ex05">

**练习 91.5 解。** $D=0$ 处处给 $E=0$，由第 91.1 节三维曲率算子全部特征值为零；由于该算子自伴且在主标架下对角，其全部矩阵分量为零，等价于 Riemann 曲率张量为零。亦可由 (91.1) 得 $P=(R/2)g$，取迹得 $R=3R/2$，故 $R=P=0$。从这一时刻开始，已有光滑时间内练习 89.3 给 $P=0$ 始终，因而 $g_t=-2P=0$，仍是原时刻的平坦度量。若只是某点有一个零截面，曲率算子可有另两个非零特征值；例如圆柱积模型的主截面列表 $(\kappa,0,0)$，并不能由零截面推出全点乃至全局平坦。

</div>

## 第九十二章

<div data-mb-solution="ch92-ex01-answer" data-mb-for="ch92-ex01">

**练习 92.1 解。** 由 (92.1)，$Lu=0$ 时，
$$
 L|\nabla u|^2=-2|\nabla^2u|^2
                    -(h+2\operatorname{Ric})(\nabla u,\nabla u).
$$
最后一项由假设非正，故有 $L|\nabla u|^2\le-2|\nabla^2u|^2$。而 $L(u^2)=-2|\nabla u|^2$ 完全不需要度量满足 Ricci 流，只需 $u$ 是热解。因此 $L(t|\nabla u|^2+u^2/2)\le-2t|\nabla^2u|^2\le0$，与 (92.3) 的最大值论证相同。将 $u$ 减去初始振幅区间的中点，得到 (92.4)。只有梯度演化的精确消项一般变成不等式，而不是精确等式。

</div>

<div data-mb-solution="ch92-ex02-answer" data-mb-for="ch92-ex02">

**练习 92.2 解。** 写 $u(x,t)=a(t)\omega_1(x)$，$g(t)=r^2(t)\sigma$，其中 $\sigma$ 为单位球面度量。空间 Laplace 为 $r^{-2}\Delta_\sigma$，故 $a'=-na/r^2$，初值 $a(0)=1$。由于 $(r^2)'=-2(n-1)$，
$$
 a(t)=\left(\frac{r(t)^2}{r_0^2}\right)^{n/(2(n-1))}.
$$
在单位球面上 $\nabla_\sigma \omega_1$ 是第一环境常向量的切向投影，所以梯度范数平方为 $1-\omega_1^2$。对切向投影求协变导数，切向项为 $-\omega_1$ 乘恒等变换，故 $\nabla_\sigma^2\omega_1=-\omega_1\sigma$。当前度量与初始度量的连接相同，得到
$$
 e=|\nabla u|^2=\frac{a^2}{r^2}(1-\omega_1^2),\qquad
 |\nabla^2u|^2=\frac{n a^2}{r^4}\omega_1^2 .
$$
由 $a'$ 和 $r^2$ 的导数，$(a^2/r^2)'=-2a^2/r^4$；从 $\Delta_\sigma \omega_1^2=2-2(n+1)\omega_1^2$ 得
$$
 \partial_t e=-\frac{2a^2}{r^4}(1-\omega_1^2),\qquad
 \Delta_g e=\frac{a^2}{r^4}(-2+2(n+1)\omega_1^2).
$$
相减确等于 $-2n a^2\omega_1^2/r^4=-2|\nabla^2u|^2$，独立核对 (92.2)。

</div>

<div data-mb-solution="ch92-ex03-answer" data-mb-for="ch92-ex03">

**练习 92.3 解。** 由 (92.5)，$q=|\nabla u|^2/u$ 满足 $(\partial_t-\Delta)q=-2u|\nabla^2\log u|^2\le0$，因为 $u>0$。任意紧光滑时间段上应用最大值原理，得从任意早期时刻至之后的空间最大值不增加。如果某时刻 $\nabla^2\log u=0$ 处处成立，则取迹有 $\Delta\log u=0$。在该时刻的紧闭流形上用分部积分，
$$
 0=-\int_M(\log u)\Delta\log u\,dV_g
     =\int_M|\nabla\log u|^2dV_g.
$$
被积函数连续非负，故 $\nabla\log u=0$。连通性使 $\log u$、从而 $u$ 为空间常数。

若流形不连通，则同样的积分得每一连通分支上为常数，但不同分支的常数不必相同；原题连通性用于保证整个空间常值。

</div>

<div data-mb-solution="ch92-ex04-answer" data-mb-for="ch92-ex04">

**练习 92.4 解。** 平坦单位圆周的 Laplace 为 $\partial_{xx}$，所以 $u_t=-\epsilon e^{-t}\cos x=u_{xx}$。初时最大值 $A=1+\epsilon$，最小值 $1-\epsilon>0$，在任何 $t\ge0$ 仍有 $u\ge1-\epsilon$ 且 $u\le1+\epsilon$。于是 (92.6) 的具体表达式为
$$
 \frac{t\epsilon^2 e^{-2t}\sin^2 x}{(1+\epsilon e^{-t}\cos x)^2}
    \le \log\left(\frac{1+\epsilon}{1+\epsilon e^{-t}\cos x}\right).
$$
左侧非负且分母严格为正，右侧对数自变量至少为一。该显式模型满足 (92.6) 的全部假设，故由梯度估计成立。若 $\epsilon>1$，初值部分为负，不能应用正热解的对数估计；若 $\epsilon=1$，初值有零点，须先作正化或从较晚的正时刻开始。

</div>

<div data-mb-solution="ch92-ex05-answer" data-mb-for="ch92-ex05">

**练习 92.5 解。** 由假设 $\sqrt{\log(A/u(x,t))}\le\eta$。任何满足 $d_{g(t)}(x,y)\le r$ 的点，由 (92.7) 得
$$
 \sqrt{\log(A/u(y,t))}\le\eta+\frac r{2\sqrt t}.
$$
两个量非负，所以平方后重排得
$$
 u(y,t)\ge A\exp\left(-\left(\eta+\frac r{2\sqrt t}\right)^2\right)>0 .
$$
当 $\eta=0$ 时正是第 92.4 节的 Gaussian 型空间下界。不需要假定该球的体积或截面曲率符号，也不比较两个不同时刻的距离。

若只知道当前某点值而未达到初始最大值，取 $\eta=\sqrt{\log(A/u(x,t))}$ 即得到相应的空间下界，无须假设热解在正时刻仍能取到 $A$。

</div>

## 第九十三章

<div data-mb-solution="ch93-ex01-answer" data-mb-for="ch93-ex01">

**练习 93.1 解。** 传播给 $P_{0,t}h=e^{-k^2t}\cos(kx)$，又
$$
 P_{0,t}(h^2)=\tfrac12(1+e^{-4k^2t}\cos(2kx)),\qquad
 P_{0,t}(|h'|^2)=\tfrac{k^2}{2}(1-e^{-4k^2t}\cos(2kx)).
$$
在 $x=\pi/(2k)$，$\cos kx=0,\ \sin kx=1,\ \cos2kx=-1$。记 $z=k^2t$，则方差为 $(1-e^{-4z})/2$，传播后的梯度平方为 $k^2e^{-2z}$，初始梯度平方的传播为 $k^2(1+e^{-4z})/2$。因此 (93.3) 两边变为
$$
 2z e^{-2z}\le\tfrac12(1-e^{-4z})\le z(1+e^{-4z}).
$$
左式除以 $e^{-2z}>0$ 等价于 $2z\le\sinh(2z)$，由 $\cosh\ge1$ 积分得到；右式等价于 $\tanh(2z)\le2z$，由 $(\tanh)'=1/\cosh^2\le1$ 积分得到。故这个显式非恒定模式同时核对了两端系数。

当 $z>0$，$\sinh(2z)>2z$ 且 $\tanh(2z)<2z$，故该非恒定模式在指定点两个界均严格；在 $t=0$ 有两端零等号。

</div>

<div data-mb-solution="ch93-ex02-answer" data-mb-for="ch93-ex02">

**练习 93.2 解。** 因紧性，$f$ 有界，足够小的 $|\epsilon|$ 使 $h=1+\epsilon f>0$ 且 $u=1+\epsilon P_{s,t}f>0$。展开
$$
 (1+\epsilon f)\log(1+\epsilon f)
             =\epsilon f+\tfrac12\epsilon^2 f^2+O(\epsilon^3).
$$
误差在空间上一致，故传播不放大其一致范数。线性项在熵差中消掉，得
$$
 \mathcal D=\tfrac12\epsilon^2\big(P_{s,t}(f^2)-(P_{s,t}f)^2\big)
                           +O(\epsilon^3).
$$
两端梯度量则分别是
$$
 \frac{\epsilon^2|\nabla P_{s,t}f|_{g(t)}^2}{1+\epsilon P_{s,t}f},
 \qquad
 P_{s,t}\left(\frac{\epsilon^2|\nabla_{g(s)}f|^2}{1+\epsilon f}\right).
$$
将 (93.4) 除以 $\epsilon^2/2$ 并令 $\epsilon\to0$。各分母一致趋于一，由传播算子的最大范数估计可通过极限，所得即 (93.3) 的双边界。

</div>

<div data-mb-solution="ch93-ex03-answer" data-mb-for="ch93-ex03">

**练习 93.3 解。** 对 $q=|\nabla u|^2/u$，由 (93.6) 与 (92.5)，
$$
 \frac d{dt}\int u\log u\,dm_t=-\int q\,dm_t,\qquad
 \frac d{dt}\int q\,dm_t=-2\int u|\nabla^2\log u|^2dm_t\le0.
$$
第一式用 $L(u\log u)=-q$。沿时间积分，利用 $\int q(T)dm_T\le\int q(t)dm_t\le\int q(s)dm_s$，得到
$$
 (T-s)\int\frac{|\nabla u(T)|^2}{u(T)}dm_T
 \le\int h\log h\,dm_s-\int u(T)\log u(T)\,dm_T
 \le (T-s)\int\frac{|\nabla_{g(s)}h|^2}{h}\,dm_s .
$$
由于 $\int u\,dm_t$ 不随时间改变，把每个端点的 $\int u\log u$ 都减去共同的质量乘其对数，并不会改变中间的熵差，故也可写成相对这些概率测度的熵差形式。

</div>

<div data-mb-solution="ch93-ex04-answer" data-mb-for="ch93-ex04">

**练习 93.4 解。** 记 $\tau=t-s>0$，实线热传播在目标点 $x$ 给初始函数关于密度
$$
 (4\pi\tau)^{-1/2}\exp(-(y-x)^2/(4\tau))
$$
的积分。该 Gaussian 的均值为 $x$、方差为 $2\tau$，由奇偶性和一次分部积分可核对；线性函数及其平方都在它下可积。因此 $Ph=ax+b$，$P(h^2)-(Ph)^2=2\tau a^2$，同时 $|\partial_x Ph|^2=a^2$、$P(|h'|^2)=a^2$。左右两端 $2\tau$ 乘梯度平方均为 $2\tau a^2$。尽管实线不是紧闭流形，这个具体显式传播上的直接计算说明时间系数的自然尺度，也实现了两端等号。

</div>

<div data-mb-solution="ch93-ex05-answer" data-mb-for="ch93-ex05">

**练习 93.5 解。** 写 $\mu=\mu^s_{x,t}$、$\tau=t-s$。第 93.3 节对 $h=f^2+\epsilon$ 使用正热解的不等式，再用 $r\log r$ 于零连续及 $|\nabla h|^2/h\le4|\nabla f|^2$，故极限对任意实 $f$ 合法，且
$$
 \int f^2\log f^2d\mu-\left(\int f^2d\mu\right)
               \log\left(\int f^2d\mu\right)\le4\tau\int|\nabla_{g(s)}f|^2d\mu.
$$
设 $m=\int f^2d\mu>0$，令 $F=f/\sqrt m$，则 $\int F^2d\mu=1$，且 $F^2\log F^2=m^{-1} f^2(\log f^2-\log m)$（零点按连续延拓解释）。上式除以 $m$，即
$$
 \int F^2\log F^2d\mu\le4\tau\int|\nabla_{g(s)}F|^2d\mu.
$$
正规化只乘一个恒定标量，梯度平方也相同倍率缩放；即使原函数有零点也不需要对它直接取对数求导。

若原函数的平方积分为零，则不需进行正规化，左端已为零，最初的非正规化不等式仍然有效。

</div>

## 第九十四章

<div data-mb-solution="ch94-ex01-answer" data-mb-for="ch94-ex01">

**练习 94.1 解。** 记 $g_r=g(r^2)$，$V=\sigma'$。对定端点变分场 $Y$，(94.3) 的一阶变分为
$$
 \int_0^b\big(\langle D_rY,V\rangle+2r^2\langle\nabla R,Y\rangle\big)dr .
$$
由 $\partial_rg_r=4r\operatorname{Ric}$，
$$
 \frac d{dr}\langle Y,V\rangle
      =\langle D_rY,V\rangle+\langle Y,D_rV\rangle
                                 +4r\operatorname{Ric}(Y,V).
$$
分部积分、端点 $Y=0$，得到内部变分方程 $D_rV+4r\operatorname{Ric}^\sharp V-2r^2\nabla R=0$，即 (94.7)。又 $s=r^2$、$V=2rX$，有 $D_rV=2X+4r^2D_sX$。代入并除以 $4r^2$，得
$$
 D_sX+\frac{X}{2s}+2\operatorname{Ric}^\sharp X-\frac12\nabla R=0 ,
$$
恰为 (94.6)。两式等价只在 $s>0$ 作这个除法；新参数的方程在初端 $r=0$ 依旧正则。

</div>

<div data-mb-solution="ch94-ex02-answer" data-mb-for="ch94-ex02">

**练习 94.2 解。** 静止 Ricci 平坦意味着 $R=0,\ g(s)=g$，所以 (94.3) 只余动能。所有路径的动能满足
$$
 \tfrac12\int_0^b|\sigma'|^2dr
 \ge\frac1{2b}\left(\int_0^b|\sigma'|dr\right)^2
 \ge\frac{d_g(p,q)^2}{2b}.
$$
以恒速度参数化的一条最短测地线达到等号，因此 $L=d_g(p,q)^2/(2\sqrt\tau)$，$\ell=d_g(p,q)^2/(4\tau)$。例如在平坦圆周上，基点的对径点有两条相反方向的等长极小弧；距离平方从两侧的导数互为相反且非零，故不光滑。更高维平坦环面中也可沿某一圆周因子构造同样例子。这表明静态平坦性并不排除全局最小路径的竞争。

另如在平坦单位圆周取角坐标 $\theta\in[0,2\pi]$，以 $p=0$，则 $\ell=\min(\theta^2,(2\pi-\theta)^2)/(4\tau)$，在 $\theta=\pi$ 的两支导数分别为 $\pi/(2\tau)$ 与 $-\pi/(2\tau)$。这明确给出割点不可微的单侧导数。

</div>

<div data-mb-solution="ch94-ex03-answer" data-mb-for="ch94-ex03">

**练习 94.3 解。** 写 $b=\sqrt\tau$、$c(r)=1+2\lambda r^2>0$、$I=\int_0^b c(r)^{-1}dr$。曲率 $R=n\lambda/c(r)$ 是空间常数，势能部分与路径无关。对动能，带权 Cauchy–Schwarz 给
$$
 d_0^2\le\left(\int_0^b|\sigma'|_{g_0}dr\right)^2
                   \le I\int_0^b c(r)|\sigma'|_{g_0}^2 dr .
$$
沿任意 $g_0$ 最短测地线，以速度 $d_0/(I c(r))$ 行进，最终精确走完长度 $d_0$，两次不等式取等。因此最小动能是 $d_0^2/(2I)$。势能积分为
$$
 \int_0^b 2r^2\,\frac{n\lambda}{c(r)}dr
          =n\int_0^b(1-c(r)^{-1})dr=n(b-I).
$$
故
$$
 \ell(q,\tau)=\frac{d_0^2}{4bI}+\frac n2\left(1-\frac Ib\right).
$$
当 $\lambda=0$ 时，$c=1$ 且 $I=b$，式子退化为 $d_0^2/(4\tau)$。该最小路径的速度一般随尺度变化，故固定旧度量下的匀速路径未必使加权动能最小。

若希望将一维积分写成初等函数，在 $\lambda>0$ 时 $I=\arctan(b\sqrt{2\lambda})/\sqrt{2\lambda}$；$\lambda<0$ 时写 $a=\sqrt{-2\lambda}$，则 $I=\operatorname{artanh}(ab)/a$（要求 $ab<1$）。两式随 $\lambda\to0$ 都趋于 $b$。

</div>

<div data-mb-solution="ch94-ex04-answer" data-mb-for="ch94-ex04">

**练习 94.4 解。** 在 Euclidean 模型中，最小路径是 $\gamma(s)=p+\sqrt{s/\tau}(q-p)$，故终端 $X(\tau)=(q-p)/(2\tau)$。而 $\nabla_q\ell=(q-p)/(2\tau)$，吻合端点梯度公式。时间偏导与梯度平方为
$$
 \partial_\tau\ell=-\frac{|q-p|^2}{4\tau^2},\qquad
 |\nabla\ell|^2=\frac{|q-p|^2}{4\tau^2}.
$$
由于 $R=0$，(94.8) 右侧为 $-\frac12|q-p|^2/(4\tau^2)-\ell/(2\tau)=-|q-p|^2/(4\tau^2)$，与左侧相等。

</div>

<div data-mb-solution="ch94-ex05-answer" data-mb-for="ch94-ex05">

**练习 94.5 解。** 假设极小路径 $\sigma$ 的 $[0,r_1]$ 部分并非最小，则存在同端点的允许路径 $\widetilde\sigma$，使该段的 (94.3) 积分严格较小。将它与后段 $\sigma|_{[r_1,b]}$ 拼接，因两者在拼接点同值，所得路径绝对连续且分段有 $L^2$ 速度，全段仍有 $L^2$ 速度。积分按时间区间可加，因此整条新路径的作用量严格更小，与最小性矛盾。这说明从固定时空基点出发的最优子路径性质。普通空间距离的三角不等式则需要将从 $q_1$ 到 $q_2$ 的路径长度与从 $p$ 到 $q_1$ 的长度以相同规则加起来；这里作用量在不同的起始时刻、不同的曲率与权重 $\sqrt s$ 下变化，而且约化距离还除以终时的 $2\sqrt\tau$，更换拼接时序便改变这个量。因此不能直接推出普通空间三角不等式。

即使静止平直模型也已有反例：固定同一终时 $\tau$，约化距离是平方距离除以 $4\tau$，故三点沿直线取 $0,1,2$ 时两小段的约化距离之和严格小于长段的约化距离。

</div>

## 第九十五章

<div data-mb-solution="ch95-ex01-answer" data-mb-for="ch95-ex01">

**练习 95.1 解。** 因 $h=\partial_sg=2\operatorname{Ric}$，Christoffel 变分公式给
$$
 \dot\Gamma^k{}_{ij}=g^{k\ell}
       (\nabla_i\operatorname{Ric}_{j\ell}
          +\nabla_j\operatorname{Ric}_{i\ell}
          -\nabla_\ell\operatorname{Ric}_{ij}) .
$$
用正交标架 $\{Z_i\}$ 缩并输入指标等价于与 $g^{ij}$ 缩并，因此输出第 $k$ 分量为
$$
 g^{ij}\dot\Gamma^k{}_{ij}
     =g^{k\ell}\big(2\nabla^i\operatorname{Ric}_{i\ell}
                                             -\nabla_\ell R\big)=0 .
$$
最后一步由缩并 Bianchi 恒等式给出。对单一方向，$\dot\Gamma(Z_i,Z_i)$ 取的是某一线性组合的 Ricci 协变微分，Bianchi 只约束整体缩并，不能使每一项都为零。因此 (95.2) 中对应的联络时间项必须保留，直到将所有等权正交方向的二阶变分求和才消失。

</div>

<div data-mb-solution="ch95-ex02-answer" data-mb-for="ch95-ex02">

**练习 95.2 解。** 由 (95.4) 及时间变化中的内积公式，
$$
 \frac d{ds}\langle Y_i,Y_j\rangle
    =\frac1s\langle Y_i,Y_j\rangle
            -2\operatorname{Ric}(Y_i,Y_j)+2\operatorname{Ric}(Y_i,Y_j)
    =\frac1s\langle Y_i,Y_j\rangle.
$$
结合 $s=\tau$ 的终端正交条件，得 $\langle Y_i,Y_j\rangle=(s/\tau)\delta_{ij}$。因此 $Y_i=\sqrt{s/\tau}Z_i$，其中 $Z_i$ 单位正交，从而
$$
 2\sum_i|D_sY_i|^2=\frac{2s}{\tau}
       \sum_i\left|\frac{Z_i}{2s}-\operatorname{Ric}^\sharp Z_i\right|^2
   =\frac s\tau\left(\frac n{2s^2}-\frac{2R}s
                                        +2|\operatorname{Ric}|^2\right).
$$
三个系数分别来自动能的自身平方、内积交叉项以及 Ricci 平方。旧参数下 $D_sY_i=O(s^{-1/2})$，故加权的动能项为 $\sqrt s\, O(s^{-1})=O(s^{-1/2})$，在零点可积。这与新参数中变分场本来光滑的事实相容。

同理，沿选定变分场的其他加权项其增长阶分别不超过 $O(\sqrt s)$、$O(s^{3/2})$ 与 $O(s)$，因此 (95.2) 全部初端积分收敛。

</div>

<div data-mb-solution="ch95-ex03-answer" data-mb-for="ch95-ex03">

**练习 95.3 解。** 平直模型中 $R=0$，且
$$
 \partial_\tau\ell=-\frac{|q-p|^2}{4\tau^2},\quad
 \nabla\ell=\frac{q-p}{2\tau},\quad
 \Delta\ell=\frac n{2\tau},\quad
 |\nabla\ell|^2=\frac{\ell}{\tau}.
$$
代入 (95.6) 右端，前两项 $\ell/(2\tau)$ 与 $-\ell/(2\tau)$ 相消，余 $n/(2\tau)$，与左端相等。(95.7) 左边亦为 $-|\nabla\ell|^2-n/(2\tau)+|\nabla\ell|^2+n/(2\tau)=0$，故 (95.8) 取等。这里 $v=(4\pi\tau)^{-n/2}\exp(-|q-p|^2/(4\tau))$，把 $q-p=2\sqrt\tau\,y$ 换元再用一维 Gaussian 积分乘积，得 $\int_{\mathbb R^n}v\,dq=1$。

</div>

<div data-mb-solution="ch95-ex04-answer" data-mb-for="ch95-ex04">

**练习 95.4 解。** 在光滑距离域，$d=d_g(p,\cdot)$ 满足 $|\nabla d|=1$（Gauss 引理），并有 $\ell=d^2/(4\tau)$，所以在非基点处 $|\nabla\ell|^2=d^2/(4\tau^2)=\ell/\tau$。又 Ricci 平坦给 $R=0$。代入 (95.6) 得 $\Delta\ell\le n/(2\tau)$，乘以 $4\tau$ 得 $\Delta(d^2)\le2n$。在基点的正常坐标内 $d^2$ 本身光滑且 Hessian 为 $2g$，等号成立。因此距离二次方的比较不要求完整曲率张量为零；本题只需要 Ricci 平坦及非割集处最短路光滑。正则性在割集处通常失效，不能逐点使用这个计算。

</div>

<div data-mb-solution="ch95-ex05-answer" data-mb-for="ch95-ex05">

**练习 95.5 解。** 固定无移动的参数子域 $\Omega$，则由 (95.8) 和反向体积元变化 $\partial_\tau dV=R\,dV$，
$$
 \frac d{d\tau}\int_\Omega v\,dV
   =\int_\Omega(\partial_\tau v+Rv)\,dV
   \le\int_\Omega\Delta v\,dV
   =\int_{\partial\Omega}\partial_\nu v\,dA\le0.
$$
最后一步依赖额外的法向通量非正假设，而非由光滑最小路径域条件自动推出。将 $\Omega$ 扩展到整个流形时，虽整体无外边界，割集的非光滑性仍可能产生内部弱导数贡献；对截取的光滑子域积分，不保证各截取边界的通量具有适当符号或其极限消失。故需额外的整体弱次解或支撑比较论证。

</div>

## 第九十六章

<div data-mb-solution="ch96-ex01-answer" data-mb-for="ch96-ex01">

**练习 96.1 解。** 在 $\eta(z)=\sigma(bz)$ 的换参下，$\sigma'(bz)=\eta'(z)/b$、$dr=b\,dz$，动能项因而乘 $1/(2b)$；势能 $2r^2R\,dr$ 则乘 $2b^3$（留下因子 $z^2R$）。所以在 $0<b_-\le b\le b_+$，且 $g(b^2z^2)\ge c g(0)$ 时，(96.1) 的动能至少为
$$
 \frac{c}{2b_+}\int_0^1|\eta'|_{g(0)}^2dz.
$$
势能的绝对值不超过 $2b_+^3\sup|R|/3$。因此统一作用量上界给出统一 $L^2$ 速度界，与各个 $b$ 的选择无关，允许在终时间变化时仍然使用一致连续性、弱导数紧性和动能下半连续。若 $b$ 可能趋零，参数代换本身仍成立，但这套关于正终时间邻域的统一系数比较需重新检查。

</div>

<div data-mb-solution="ch96-ex02-answer" data-mb-for="ch96-ex02">

**练习 96.2 解。** 在 $r'=0$ 时 $r=0$，所有 $Y_i(0)=0$ 且 $\sigma(0)=p$，所以 $\exp_p(0)=p$；在 $r'=b'$ 时 $r=b$，$\sigma(b)=q,\ Y_i(b^2)=e_i$，因此端点正是 $q_z=\exp_q^{g(\tau)}(\sum_i z^ie_i)$，不随 $b'$ 额外移动。固定 $b'=b$，令 $z=ae_i$，则所得每一条 $a$ 方向变化曲线为 $\exp_{\sigma(r)}^{g(r^2)}(aY_i(r^2))$，恰是第 95.1 节所选测地线变分。于是 $\widehat L$ 关于 $a$ 的二阶导数是 (95.2) 对 $Y_i$ 的值；终端也是法坐标中的径向测地线，该二阶导数就是终端 Hessian 的相应分量。变分路径在 $a\ne0$ 时即使不再最小，该等式仍成立，因为我们微分的是具体竞争者作用量 $\widehat L$，只在 $a=0$ 需要它与真正的 $L$ 接触。

尤其沿第 $i$ 个终端局部坐标轴 $a\mapsto q_{ae_i}$ 是固定时刻度量的测地线，故它的二阶导数只取 Hessian 而不额外含终端路径加速度项。

</div>

<div data-mb-solution="ch96-ex03-answer" data-mb-for="ch96-ex03">

**练习 96.3 解。** 在所选紧时间段取 $C>-\inf c$，定义 $w_\epsilon=w+\epsilon e^{C(t-t_0)}$，则
$$
 \mathcal A_cw_\epsilon\ge \epsilon e^{C(t-t_0)}(C+c)>0 .
$$
初时 $w_\epsilon>u$。如果有首次接触 $(x_*,t_*)$，取接触点的光滑下支撑 $\widehat u\le u$ 且 $\widehat u=u$。此前 $w_\epsilon-u>0$，故 $w_\epsilon-\widehat u\ge0$，当前空间最小值为零；所以时间左导数非正、空间 Laplace 非负、零阶项为零。这给 $\mathcal A_c w_\epsilon-\mathcal A_c\widehat u\le0$，与 $\mathcal A_cw_\epsilon>0\ge\mathcal A_c\widehat u$ 矛盾。令 $\epsilon\downarrow0$ 得结论。不需要 $c$ 本身非负，因为指数正修正令 $C+c>0$。

</div>

<div data-mb-solution="ch96-ex04-answer" data-mb-for="ch96-ex04">

**练习 96.4 解。** 选任意正紧时间段 $[\tau_1,\tau_2]$，对初始 $v(\tau_1)$ 取一致收敛的光滑上函数 $v_j$。令 $w_j$ 解 $\partial_\tau w_j=\Delta w_j-Rw_j$、初始 $v_j$，第 96.3 节给 $v\le w_j$。又由积分分部、$\partial_\tau f=-\Delta f$、$\partial_\tau dV=R dV$，
$$
 \frac d{d\tau}\int_M f w_jdV
   =\int_M(-(\Delta f)w_j+f\Delta w_j)dV=0.
$$
因 $f\ge0$，在终点 $\int fv\le\int fw_j=\int f(\tau_1)v_j$。让 $j\to\infty$，初始积分由一致收敛和有限体积趋于 $\int f(\tau_1)v(\tau_1)$，即得到 $\int fv$ 的比较。取常数 $f=1$ 就恢复 (96.9)；一般 $f$ 提供了额外的非负测试权重。

</div>

<div data-mb-solution="ch96-ex05-answer" data-mb-for="ch96-ex05">

**练习 96.5 解。** 在 $x_*>0$ 附近，$\widehat u=x$ 与 $u=|x|$ 相等；在 $x_*<0$ 附近，$\widehat u=-x$ 与 $u$ 相等；在 $x_*=0$，可取 $\widehat u=x$，它不大于 $|x|$ 且接触点相等。这些支撑光滑、与时间无关且二阶空间导数为零，故严格满足算子 $\le0$ 的要求（取等）。相反，若有光滑 $\phi$ 在零点满足 $\phi(0)=0,\ \phi(x)\le-|x|$，从 $x>0$ 除以 $x$ 令 $x\to0^+$ 得 $\phi'(0)\le-1$；从 $x<0$ 除以负数使不等号翻转，得 $\phi'(0)\ge1$，矛盾。所以 $-|x|$ 的尖点没有这样的下支撑。这个例子说明在不可微点，下方的光滑比较对象存在性本身具有方向性；仅仅更换支撑方向并非等价的做法。

静止算子下这些函数在时间方向常值；因此其下支撑的时间导数为零。若在不可微点任意把下支撑替换为上支撑，首次接触时 $w_\epsilon-u\ge0$ 将不再保证 $w_\epsilon-\widehat u\ge0$，从而失去第96.3节所需的标量最小值论证。

</div>

## 第九十七章

<div data-mb-solution="ch97-ex01-answer" data-mb-for="ch97-ex01">

**练习 97.1 解。** 取充分小 $\tau$ 使 $1-B\tau\ge1/2$。由 (94.4) 在固定流上的局部常数形式，
$$
 \ell(q,\tau)\ge\frac{d_0(p,q)^2}{8\tau}-\frac{A\tau}{3}
                      \ge\frac{\delta^2}{8\tau}-\frac{A\tau}{3}
$$
对所考察区域成立。闭流形的体积在小时间连续有界。因此该区域的积分至多为
$$
 (4\pi\tau)^{-n/2}e^{-\delta^2/(8\tau)+A\tau/3}
                          \sup_{0\le s\le\tau_*}\operatorname{Vol}_{g(s)}M
             \le C\tau^{-n/2}e^{-\delta^2/(8\tau)}
$$
其中 $\tau_*>0$ 固定充分小。对任意 $m>0$，把此上界除以 $\tau^m$、置 $u=\delta^2/(8\tau)\to\infty$，只差一个常数而成为 $u^{n/2+m}e^{-u}$，其极限为零，例如由指数函数幂级数中次数大于 $n/2+m$ 的一项给下界。故远场贡献小于任意指定的正时间幂的主阶。

例如可取 $C=(4\pi)^{-n/2}e^{A\tau_*/3}\sup_{0\le s\le\tau_*}\operatorname{Vol}_{g(s)}(M)$。这一常数固定以后，对任意给定的 $m>0$ 都有远场贡献为 $o(\tau^m)$。

</div>

<div data-mb-solution="ch97-ex02-answer" data-mb-for="ch97-ex02">

**练习 97.2 解。** (97.4) 前的计算给 $\ell^{(a)}(q,\tau')=\ell(q,\tau'/a)$。因此 $\partial_{\tau'}\ell^{(a)}=a^{-1}\partial_\tau \ell$；又 $g^{(a)}=ag$，故 $|\nabla^{(a)}\ell^{(a)}|^2=a^{-1}|\nabla\ell|^2$、$\Delta^{(a)}\ell^{(a)}=a^{-1}\Delta\ell$。标量曲率 $R^{(a)}=a^{-1}R$，而 $\ell^{(a)}/(2\tau')=a^{-1}\ell/(2\tau)$、$n/(2\tau')=a^{-1}n/(2\tau)$。端点速度向量也乘 $a^{-1}$，故向量关系 $\nabla\ell=X$ 的两端同倍率缩放。所以 (94.8) 的标量时间等式以及 (95.7) 的每一项均乘同一因子 $a^{-1}$，其成立性不变。热核前因子从 $(4\pi\tau)^{-n/2}$ 变为 $a^{-n/2}(4\pi\tau)^{-n/2}$，体积元乘 $a^{n/2}$，相消才得到数值完全不变的积分。

</div>

<div data-mb-solution="ch97-ex03-answer" data-mb-for="ch97-ex03">

**练习 97.3 解。** 由矩形基本域中 $d^2=\sum_i x_i^2$ 以及乘积积分，
$$
 \widetilde V_p(\tau)=\prod_{i=1}^n
        (4\pi\tau)^{-1/2}\int_{-L_i/2}^{L_i/2}e^{-x_i^2/(4\tau)}dx_i
   =\prod_{i=1}^n\operatorname{erf}\left(\frac{L_i}{4\sqrt\tau}\right).
$$
当 $\tau\to\infty$，各自对小自变量 $z$ 有 $\operatorname{erf}(z)=2(z+O(z^3))/\sqrt\pi$，所以
$$
 \widetilde V_p(\tau)
    =\frac{\prod_i L_i}{(4\pi\tau)^{n/2}}
                       \left(1+O(\tau^{-1})\right).
$$
首项的时间指数来自 $n$ 个长度坐标的 Gaussian 归一化，而常数 $\prod_i L_i$ 为初始体积，故取决于各周长。基本域边界上的周期识别不影响该 Lebesgue 积分。

若保留 Taylor 展开的下一项，$\operatorname{erf}(z)=2(z-z^3/3+O(z^5))/\sqrt\pi$，得到
$$
 \widetilde V_p(\tau)=\frac{\prod_i L_i}{(4\pi\tau)^{n/2}}
    \left(1-\frac{\sum_i L_i^2}{48\tau}+O(\tau^{-2})\right).
$$
这也与下一题中矩形基本域内每个坐标的平均平方 $L_i^2/12$ 相符。

</div>

<div data-mb-solution="ch97-ex04-answer" data-mb-for="ch97-ex04">

**练习 97.4 解。** 由练习 94.2，$\ell(q,\tau)=d_g(p,q)^2/(4\tau)$。紧性保证 $d_g(p,q)$ 一致有界，于是对所有 $q$ 可一致地展开
$$
 e^{-d_g(p,q)^2/(4\tau)}
     =1-\frac{d_g(p,q)^2}{4\tau}+O(\tau^{-2}),
$$
因为指数函数在接近零的紧区间有统一二阶导数界，且距离四次方有统一上界。积分后再乘 $(4\pi\tau)^{-n/2}$，即得要求的展开式，误差在括号内为 $O(\tau^{-2})$。这里仅对有界连续的距离平方作为函数值积分，完全不需要在割集处求其梯度或 Laplace。

</div>

<div data-mb-solution="ch97-ex05-answer" data-mb-for="ch97-ex05">

**练习 97.5 解。** 半径 $r$ 的标准 $n$ 维圆球截面曲率为 $1/r^2$，Einstein 常数为 $\lambda=(n-1)/r^2$。记 $\sigma_n$ 为单位 $n$ 维圆球面的面积，初始体积为 $\sigma_n r^n$。代入 (97.6) 得
$$
 \lim_{\tau\to\infty}\widetilde V_p(\tau)
   =\left(\frac{n-1}{2\pi e r^2}\right)^{n/2}\sigma_n r^n
   =\sigma_n\left(\frac{n-1}{2\pi e}\right)^{n/2}.
$$
半径完全消去，吻合 (97.4) 的缩放不变性。第八十三章平均曲率流圆球的 Gaussian 常数却是 $\sigma_n(n/(2\pi e))^{n/2}$（将其中子流形维数取 $m=n$）。一个系数为 $n-1$，另一个为 $n$，分别来自圆球内在 Ricci 特征值与嵌入圆球平均曲率迹的不同定义，不能把两种 Gaussian 单调量认成同一个。

</div>

## 第九十八章

<div data-mb-solution="ch98-ex01-answer" data-mb-for="ch98-ex01">

**练习 98.1 解。** 记 $V=\operatorname{Vol}(M)$、$r=V^{-1}\int R\,dV$。对 $\phi=V^{-1/2}$，动能零、曲率项积分为 $r$，且 $\int\phi^2\log\phi^2dV=-\log V$，因此
$$
 \mathcal W=\tau r+\log V-\tfrac n2\log(4\pi\tau)-n.
$$
当 $\tau\downarrow0$ 时，这个具体值趋于正无穷。但 $\mu$ 是在所有光滑正归一函数上的下确界，只能推出 $\mu\le\mathcal W$。其他测试函数可在半径约 $\sqrt\tau$ 的区域集中，产生不同的熵与能量组合，因此某个常量测试的发散不提供对全部测试函数的统一下界。

</div>

<div data-mb-solution="ch98-ex02-answer" data-mb-for="ch98-ex02">

**练习 98.2 解。** 以 $\phi^2dV_0$ 为概率测度，$p=2n/(n-2)$，故
$$
 \int\phi^2\log\phi^2dV_0\le \frac2{p-2}\log\int\phi^p dV_0
      =\frac n2\log\|\phi\|_p^2
      \le\frac n2\log(C_S(E+1)).
$$
又 $R_0\ge-A$，代回 (98.1)，令 $z=\tau(E+1)$ 得
$$
 \mathcal W\ge4z-\frac n2\log z-(4+A)\tau
                              -\frac n2\log(4\pi C_S)-n .
$$
对 $z>0$，一阶导数为 $4-n/(2z)$，二阶导数为 $n/(2z^2)>0$，且两端 $z\downarrow0$ 及 $z\uparrow\infty$ 都使函数趋于正无穷。故唯一极小点在 $z=n/8$，最小值为 $n/2-(n/2)\log(n/8)$。用 $\tau\le S$ 控制负低阶项得到 (98.4)，它确实不再含当前的 $\tau$ 或测试函数的 $E$。

此时 $z=\tau(E+1)\ge\tau>0$；在整个正半轴上求下界可能牺牲常数，但所得统一下界仍适用于实际可取的 $z$ 子集。

</div>

<div data-mb-solution="ch98-ex03-answer" data-mb-for="ch98-ex03">

**练习 98.3 解。** 若不存在任何 $j$ 满足 $D_{j+1}\ge D_j$，则所有项严格递减，尤其 $D_j\le D_0<\omega_n$，与 $D_j\to\omega_n$ 矛盾。因此这样的整数至少存在一个，取其最小值 $j_*$. 在前面每一步，$D_{j+1}<D_j$，故 $D_{j_*}\le D_0$（若 $j_*=0$，直接相等）。又 $D_{j_*+1}\ge D_{j_*}$ 等价于
$$
 V(r_{j_*}/2)\ge2^{-n}V(r_{j_*}).
$$
该证明可将 $\omega_n$ 替换为任意有限正极限 $D_\infty$，须满足 $D_0<D_\infty$。它只选出一个可用的半径，并非对任意相邻尺度建立体积比估计，故不依赖全尺度倍增定理。

严格大于初值这一条件是必要的充分假设之一；仅有正极限并不保证出现非减一步，例如序列 $D_j=1+2^{-j}$ 严格递减并趋于正数一。

</div>

<div data-mb-solution="ch98-ex04-answer" data-mb-for="ch98-ex04">

**练习 98.4 解。** 度量 $g'=ag$ 下所有路径长度乘 $\sqrt a$，故 $B_{g'}(x,r')=B_g(x,r)$ 作为点集。体积元乘 $a^{n/2}$，标量曲率乘 $a^{-1}$，于是
$$
 \operatorname{Vol}_{g'}B_{g'}(x,r')
    \ge a^{n/2}\kappa r^n=\kappa(r')^n,\qquad
 R_{g'}\le a^{-1}r^{-2}=(r')^{-2}.
$$
这核对了不塌缩体积比的尺度不变性；具体的统一常数由初始几何和观察时间确定，不能在不同时空尺度范围内无条件保持相同的来源。

</div>

<div data-mb-solution="ch98-ex05-answer" data-mb-for="ch98-ex05">

**练习 98.5 解。** 将球在短周长圆周因子及其他因子下投影。第一因子长度仅为 $\epsilon$，而其余 $n-1$ 个周长均为二；半径 $r=1/4$ 小于这些圆周的注入半径一，所以投影包含在标准 Euclidean $(n-1)$ 维半径 $r$ 的球中。因积度量投影不会增加距离，原球包含在短圆周全体与该投影球的积集中，故
$$
 \operatorname{Vol} B(x,r)\le\epsilon\,\omega_{n-1}r^{n-1},\qquad
 \frac{\operatorname{Vol} B(x,r)}{r^n}
                       \le\omega_{n-1}\frac{\epsilon}{r}\to0 .
$$
每个环面本来都平坦、可静止演化；但初始几何随 $\epsilon$ 变化。第 98.2 节中 $C_S$、$m_*$ 进而 $\kappa$ 都依赖初始度量及观测范围，不能跨这族度量任意固定。反例只排除不带任何初始几何依赖的普适常数。

实际上固定 $r=1/4$、$0<\epsilon<2r$ 时，可将短因子的基本区间取为 $[-\epsilon/2,\epsilon/2]$，其余因子在所考察尺度下为 Euclidean 球截面，故
$$
 \operatorname{Vol}B(x,r)=\omega_{n-1}\int_{-\epsilon/2}^{\epsilon/2}(r^2-z^2)^{(n-1)/2}\,dz .
$$
特别地 $n=3$ 时，除以 $r^3$ 得精确体积比 $\pi(\epsilon/r-(\epsilon/r)^3/12)$。若 $\epsilon\ge2r$，则体积比为普通三维单位球的 $4\pi/3$；在临界 $\epsilon=2r$ 时两公式相等。这说明短因子周长低于观察球直径时，球内部分出现沿短周期的识别。

</div>

## 第九十九章

<div data-mb-solution="ch99-ex01-answer" data-mb-for="ch99-ex01">

**练习 99.1 解。** 对 $\int\phi^2dV=1$ 的归一函数，在 $\phi^2dV$ 中 Jensen 给
$$
 \log\int|\phi|dV=\log\int_{\phi\ne0}\frac1{|\phi|}\phi^2dV
    \ge-\int\log|\phi|\,\phi^2dV=-\tfrac12\int\phi^2\log\phi^2dV.
$$
若 $|\phi|$ 为空间常数并等于 $V^{-1/2}$，则概率测度下 $1/|\phi|$ 为常数，Jensen 当且仅当该随机变量为常数时取等；此处两边分别为 $\log\sqrt V$ 与同一个值。将此熵下界与 (99.2) 组合为 $\|\phi\|_1^{-4/n}\le C_N(E+D)$。对任意非零 $f$，归一 $\phi=f/\|f\|_2$ 给

Jensen 的一般等号条件是 $|\phi|$ 在其非零集合上相对于 $\phi^2 dV$ 几乎处处为常数；若原函数为光滑函数且流形连通，非零常值的绝对值集合还必须是全流形（连续性排除由正值跳至零值）。原题给的常绝对值归一函数满足该条件，并不预设整个测度支持上的其他等号情形。
$$
 \left(\frac{\|f\|_2}{\|f\|_1}\right)^{4/n}
     \le C_N\left(\frac{\|\nabla f\|_2^2}{\|f\|_2^2}+D\right).
$$
乘以 $\|f\|_1^{4/n}\|f\|_2^2$，得到 (99.3) 中要求的所有指数。

</div>

<div data-mb-solution="ch99-ex02-answer" data-mb-for="ch99-ex02">

**练习 99.2 解。** $K\le0$ 时 $D=r_0^{-2}$。对常函数 $f=1$，$\|f\|_2=\sqrt V$、$\|f\|_1=V$、动能为零。(99.3) 成为
$$
 V^{1+2/n}\le C_N r_0^{-2} V^{1+4/n},
 \quad\text{即}\quad V\ge C_N^{-n/2}r_0^n.
$$
常函数的非零部分遍布流形，故上述应用需要全局标量曲率上界以使用同一 $D$。球的指示函数在边界一般不光滑，且通常不具有证明所需的有限梯度能量；以光滑截断替代会产生非零梯度代价。

</div>

<div data-mb-solution="ch99-ex03-answer" data-mb-for="ch99-ex03">

**练习 99.3 解。** 若 $V(r)/r^n\ge\omega_n$ 已得下界，否则按 (98.6) 选 $s\le r$，$V(s/2)\ge2^{-n}V(s)$、$V(s)/s^n\le V(r)/r^n$。取第 98.4 节同一个 Lipschitz 截断 $\psi$；(99.3) 可经那里证明的一致及 $H^1$ 光滑逼近延拓至它，因为曲率熵版本 (99.1) 已可对该极限使用，且所有所需范数连续。于是

在使用局部曲率上界时，先按第98.4节将未加曲率上界的熵式 (99.1) 通过光滑近似延拓到原 Lipschitz 截断；再对极限函数使用它的支持区域上的 $K$。无需假定近似序列的支持仍完全位于原球内。
$$
 \|\psi\|_2^2\ge2^{-n}V(s),\quad
 \|\psi\|_1\le V(s),\quad
 \int|\nabla\psi|^2\le4s^{-2}V(s).
$$
又支持区域上 $R\le s^{-2}$，$s\le r\le r_0$，故 $D\le2s^{-2}$。因此 (99.3) 给
$$
 2^{-(n+2)}V(s)^{1+2/n}
       \le6C_Ns^{-2}V(s)^{1+4/n}.
$$
除去正因子，得到 $V(s)/s^n\ge[2^{-(n+2)}/(6C_N)]^{n/2}$，再回到 $r$，可取 $\kappa'=\min(\omega_n,[2^{-(n+2)}/(6C_N)]^{n/2})$。这只是由熵推导的另一个不塌缩证明，常数不要求与第九十八章那一种精确相同。

</div>

<div data-mb-solution="ch99-ex04-answer" data-mb-for="ch99-ex04">

**练习 99.4 解。** 不舍弃指数，原微分不等式给
$$
 (Z^{-2/n})'\ge\frac{4e^{4D\sigma/n}}{n C_N M_1^{4/n}} .
$$
由于 $D>0$，积分后
$$
 Z(\sigma)^{-2/n}\ge Y(0)^{-2/n}
                   +\frac{e^{4D\sigma/n}-1}{D C_N M_1^{4/n}} .
$$
所以
$$
 \|w(\sigma)\|_2\le e^{D\sigma}
     \left(Y(0)^{-2/n}+
           \frac{e^{4D\sigma/n}-1}{D C_N M_1^{4/n}}\right)^{-n/4}.
$$
这里 $Y(0)=\|w_0\|_2^2>0$。丢掉初始项并用 $e^{4D\sigma/n}-1\ge4D\sigma/n$，才退回较粗的 (99.4)。保留两个项则在短时趋回初始 $L^2$ 范数，并在长时指数因子之间有补偿。

进一步舍弃初始项而保留精确指数积分，可整理得 $\|w(\sigma)\|_2\le[C_N D/(1-e^{-4D\sigma/n})]^{n/4}M_1$，故随着辅助时间增加，这个上界趋于有限常数而非指数发散。

</div>

<div data-mb-solution="ch99-ex05-answer" data-mb-for="ch99-ex05">

**练习 99.5 解。** Euclidean 热传播的显式核为
$$
 H_\sigma f(x)=\int_{\mathbb R^n}(4\pi\sigma)^{-n/2}
                   e^{-|x-y|^2/(4\sigma)}f(y)\,dy .
$$
Gaussian 指数不大于一，所以逐点取绝对值并积分给 $\|H_\sigma f\|_\infty\le(4\pi\sigma)^{-n/2}\|f\|_1$，与 (99.5) 的短时指数 $-n/2$ 一致。该模型用的是全 Euclidean 空间的齐次传播；闭流形上非零常数仍是热方程的静态解，因此一致范数不可能对所有时间按照仅有的 $\sigma^{-n/2}\|f\|_1$ 衰减至零。非齐次能量和相应时间因子补偿了紧空间的长期行为。

</div>

## 第一百章

<div data-mb-solution="ch100-ex01-answer" data-mb-for="ch100-ex01">

**练习 100.1 解。** 当 $K=0$，模型球体积 $V_0(r)=\omega_n r^n$，于是 (100.3) 成为
$$
 N\le \frac{2^n\omega_n}{\kappa}
                         \left(\frac{R+\epsilon/2}{\epsilon}\right)^n .
$$
若 $0<\epsilon\le R$（并且仍满足原假设 $\epsilon\le s_0$），有 $R+\epsilon/2\le3R/2$，从而
$$
 N\le\frac{3^n\omega_n}{\kappa}\left(\frac R\epsilon\right)^n.
$$
这里的 $C=3^n\omega_n/\kappa$ 不再依赖观察半径；在负 Ricci 下界的情况，模型体积中的指数因子一般还会引入对观察半径的依赖。

应用时仍须有 $\epsilon\le s_0$，因为这是原点集小球体积下界的尺度范围，不能仅由 $\epsilon\le R$ 自动推出。

</div>

<div data-mb-solution="ch100-ex02-answer" data-mb-for="ch100-ex02">

**练习 100.2 解。** 若 $d(x,y)\le R$，则对任意 $z\in B(x,2R)$，三角不等式给 $d(y,z)<R+2R=3R$，故 $B(x,2R)\subset B(y,3R)$。从 $\operatorname{Ric}\ge0$ 的 Bishop–Gromov 比较，$s\mapsto V_y(s)/s^n$ 单调非增，因而对于 $0<s\le3R$，
$$
 \frac{V_y(s)}{s^n}\ge\frac{V_y(3R)}{(3R)^n}
        \ge\frac{V_x(2R)}{(3R)^n}\ge\nu(2/3)^n .
$$
这给统一小球下界。这里比较的方向至关重要：先用较大球的体积下界，再借非增比值向更小球传递。仅有 Bishop 的绝对上界并不能凭空产生下界。

</div>

<div data-mb-solution="ch100-ex03-answer" data-mb-for="ch100-ex03">

**练习 100.3 解。** 记 $s_*=\min(s_0,1)$，$\epsilon_k=2^{-k}s_*$。由 (100.4)，
$$
 N_k\le\left\lceil
 \frac{2^n\omega_n (R+s_*/2)^n e^{(n-1)\sqrt K(R+s_*/2)}}
                    {\kappa s_*^n}\,2^{kn}\right\rceil
      \le C\,2^{kn}+1,
$$
其中 $C$ 为与 $k$ 无关的上述系数。向上取整使点数至多增加不到一，不改变 $2^{kn}$ 的增长阶；该结论只是有限网基数的统一上界。

</div>

<div data-mb-solution="ch100-ex04-answer" data-mb-for="ch100-ex04">

**练习 100.4 解。** 假设 $a,b>0$，以 $u\in[0,1]$ 参数化对应 $\mathcal C=\{(au,bu)\}$，显然两个投影满射。任意两对点的距离误差为 $|a-b||u-v|\le|a-b|$，取 $u=0,v=1$ 达到上界。另一方面若 $a\ge b$，在任意对应中令两对点分别包含第一个区间的零点与末点 $a$；第二因子的相应距离至多 $b$，所以扭曲至少为 $a-b$。若 $b>a$，交换两空间作同样证明。因此 $\inf\operatorname{dis}=|a-b|$，GH 距离为 $|a-b|/2$。当 $b=0$，唯一满射关系将每一点配给单点，其扭曲恰为 $a$，故距离为 $a/2$，同一公式仍有效。

</div>

<div data-mb-solution="ch100-ex05-answer" data-mb-for="ch100-ex05">

**练习 100.5 解。** 记网格为 $\{a_i\}_{i=1}^m$ 和 $\{b_i\}_{i=1}^m$。构造
$$
 \mathcal C=\bigcup_{i=1}^m
        \{(x,y):d_X(x,a_i)\le\epsilon,\ d_Y(y,b_i)\le\epsilon\}.
$$
因两网格都覆盖全部空间，投影满射。若两对点分别由指标 $i,j$ 支持，则
$$
 \begin{aligned}
 |d_X(x,x')-d_Y(y,y')|
 &\le |d_X(x,x')-d_X(a_i,a_j)|\\
 &\quad+|d_X(a_i,a_j)-d_Y(b_i,b_j)|
       +|d_Y(b_i,b_j)-d_Y(y,y')|\\
 &\le2\epsilon+\eta+2\epsilon .
 \end{aligned}
$$
故 $d_{\mathrm{GH}}\le(4\epsilon+\eta)/2$。若点数不同，未必存在一个可覆盖所有网格标签的一一编号，题目给出的矩阵误差条件也无法按同样的方阵逐项比较；可能通过多对一关系构造新的近似对应，但须重新控制其扭曲。

若两网格数目不同但有满射的标签对应，仍可尝试相同的邻域并集构造；关键是必须对该对应中的任意两对标签统一控制距离差，不能仅凭两组网各自有限而得同样的 $\eta$。

</div>

## 第一百零一章

<div data-mb-solution="ch101-ex01-answer" data-mb-for="ch101-ex01">

**练习 101.1 解。** 常数倍乘 $g'=Qg$ 不改变 Levi-Civita 联络，因此 Riemann 曲率算子与作为协变二阶张量的 Ricci 均不变。逆度量为 $g'^{-1}=Q^{-1}g^{-1}$，故混合 Ricci 算子
$$
 g'^{-1}\operatorname{Ric}_{g'}=Q^{-1}g^{-1}\operatorname{Ric}_g.
$$
若 $e_1,e_2$ 是旧度量单位正交向量，新单位向量为 $Q^{-1/2}e_1,Q^{-1/2}e_2$。在 $(0,4)$ 曲率评价中四个输入使倍率为 $Q^{-2}$，而张量内积使用 $g'$ 乘 $Q$，所以截面曲率乘 $Q^{-1}$。标量曲率则是混合 Ricci 算子的迹，也乘 $Q^{-1}$。这与 (101.2) 的范数缩放一致。

</div>

<div data-mb-solution="ch101-ex02-answer" data-mb-for="ch101-ex02">

若取 $Q=q_i=|\operatorname{Rm}(z_i,\tau_i)|$ 放大，由 (101.2) 只能保证该点的归一化曲率为一。若观察区域其他点或此前时刻的曲率达到 $10q_i$，则缩放后仍为十。单点曲率数据不能排除更大的值。改取 $M\times[0,\tau_i]$ 上的实际最大值 $Q_i\ge q_i$ 及其取值点 $(x_i,t_i)$，则旧时刻 $t\le t_i$ 的所有空间点均满足 $|\operatorname{Rm}|\le Q_i$，归一化后的全部过去时空域遂有统一曲率上界一。对未来正时间的控制仍需其他信息。

</div>

<div data-mb-solution="ch101-ex03-answer" data-mb-for="ch101-ex03">

**练习 101.3 解。** 由常数度量乘 $Q_i$ 使距离乘 $\sqrt{Q_i}$，
$$
 B_{g_i(s)}(y,\rho)
   =B_{g(t_i+s/Q_i)}(y,\rho/\sqrt{Q_i})
$$
作为点集相同。若 $r=\rho/\sqrt{Q_i}$，旧球的非塌缩给 $\operatorname{Vol}_{g}B_g(y,r)\ge\kappa r^n$，而新体积乘 $Q_i^{n/2}$，故 $\operatorname{Vol}_{g_i(s)}B(y,\rho)\ge Q_i^{n/2}\kappa(\rho/\sqrt{Q_i})^n=\kappa\rho^n$。若直接取 $\rho=1$，由完整曲率范数界我们一般只得 $R_{g_i}\le n(n-1)$，它不保证 $R_{g_i}\le1$。旧球遂只能保证 $R_g\le n(n-1)Q_i$，而所需上界为 $r^{-2}=Q_i$，不等式不必成立。因此原证明选择 $\rho_*$ 才能严格符合标量上界条件。

</div>

<div data-mb-solution="ch101-ex04-answer" data-mb-for="ch101-ex04">

**练习 101.4 解。** 令 $c=(n-1)|s_2-s_1|$，由 (101.7) 得对任意 $r>0$ 的开球，
$$
 B_{g_i(s_1)}(x,r e^{-c})
   \ \subset\ B_{g_i(s_2)}(x,r)
   \ \subset\ B_{g_i(s_1)}(x,r e^c).
$$
例如，第一个包含由 $d_2\le e^c d_1<r$；第二个由 $d_1\le e^c d_2<e^c r$。又度量双边比较给自伴正定变换 $g_i(s_1)^{-1}g_i(s_2)$ 的全部特征值介于 $e^{-2c}$ 与 $e^{2c}$。体积密度之比是该变换行列式的正平方根，所以
$$
 e^{-nc}\le\frac{dV_{g_i(s_2)}}{dV_{g_i(s_1)}}\le e^{nc}.
$$
这里的体积元比较只在相同参数点作逐点陈述，不把不同时间的球直接视为相同点集。

对固定的可测点集 $E$，体积密度比较还可积分为 $e^{-nc}\operatorname{Vol}_{g_i(s_1)}(E)\le\operatorname{Vol}_{g_i(s_2)}(E)\le e^{nc}\operatorname{Vol}_{g_i(s_1)}(E)$。若比较移动半径球，其点集通常不同，须结合前面的球包含关系使用。

</div>

<div data-mb-solution="ch101-ex05-answer" data-mb-for="ch101-ex05">

**练习 101.5 解。** 标准圆球截面曲率 $\kappa(t)=1/r(t)^2$，在单位正交标架中 $R_{ijkl}$ 的非零分量为常曲率张量的两种 Kronecker 组合，所以每对不同指标给两个平方为 $\kappa^2$ 的分量，总平方范数为 $2n(n-1)\kappa^2$。因此
$$
 Q_i=\frac{\sqrt{2n(n-1)}}{r(t_i)^2}.
$$
旧半径平方在缩放后乘 $Q_i$，从而
$$
 \widehat r_i(s)^2
       =Q_i r(t_i+s/Q_i)^2
       =\sqrt{2n(n-1)}-2(n-1)s.
$$
故归一化后的模型在整个对应时空域上一致同形。负时间下界为 $-Q_i t_i\to-\infty$，正时间端点由
$$
 Q_i(T-t_i)=\frac{\sqrt{2n(n-1)}}{2(n-1)}
$$
给定（因为 $r^2(t_i)=2(n-1)(T-t_i)$）。在 $s=0$ 曲率范数恰为一，而 $s<0$ 时半径平方更大、范数更小，直接核对 (101.4)。又 $s=0$ 的所有归一球面具有固定正半径，固定小尺度上的球体积比有正下界，与 (101.5) 的同一尺度结论一致。

</div>

## 第一百零二章

<div data-mb-solution="ch102-ex01-answer" data-mb-for="ch102-ex01">

**练习 102.1 解。** 在正交标架中 $T_{ijkl}=\kappa(\delta_{jk}\delta_{il}-\delta_{ik}\delta_{jl})$。对四指标平方后求和，两个 Kronecker 乘积的平方各有 $n^2$ 项，交叉乘积只有 $i=j=k=l$ 时非零，故
$$
 |T|^2=\kappa^2(2n^2-2n)=2n(n-1)\kappa^2 .
$$
缩并给 $P=(n-1)\kappa g$、$R=n(n-1)\kappa$，从而 $|P|^2=n(n-1)^2\kappa^2$。比较 $|P|^2\le n|T|^2$ 等价于 $n(n-1)^2\le2n^2(n-1)$，成立（$n=1$ 或 $\kappa=0$ 时两者为零）。这个具体模型说明普通 Cauchy–Schwarz 所给维数系数不要求是锐系数。

</div>

<div data-mb-solution="ch102-ex02-answer" data-mb-for="ch102-ex02">

**练习 102.2 解。** 将 $k=3$ 及 $LA=0$ 代入 (102.7)：
$$
 L|A|^2\le-2|\nabla A|^2+6|P||A|^2
                         \le6K|A|^2 .
$$
于是 $e^{-6Kt}|A|^2$ 为标量热次解，在紧闭流形上最大值不增加。因此
$$
 \max_M|A(t)|\le e^{3Kt}\max_M|A(0)|.
$$
即使方程 $LA=0$ 不含额外代数反应项，范数仍含时变逆度量的贡献；该指数因子正是由度量时间变分估计产生。

</div>

<div data-mb-solution="ch102-ex03-answer" data-mb-for="ch102-ex03">

**练习 102.3 解。** 对协变四阶张量 $T$，交换作用是四个负项，每项含一个曲率变换 $R^M(e_a,e_i)$ 作用到一个协变输入。用正交标架展开这个变换，再对输出指标 $m$ 求和，每项为至多 $n$ 个曲率分量乘 $T$ 分量。此处两者都是同一个四阶曲率张量的分量，各自的绝对值不超过 $|T|$。外面的 $a$ 仍有至多 $n$ 项，所以对每个固定 $i,j,k,l$，
$$
 \left|\sum_a([\nabla_a,\nabla_i]T)_{ajkl}\right|
                       \le4n^2|T|^2.
$$
全部四指标有 $n^4$ 个分量，故该张量整体范数至多 $n^2\cdot4n^2|T|^2=4n^4|T|^2$。其他缩并同理；含 $P$ 的项先用 $|P|\le\sqrt n|T|$ 控制即可。因此有限项求和仍可用一个只依赖 $n$ 的常数乘 $|T|^2$ 控制，即 (102.6)。

例如将 (102.5) 中的四项逐分量估为 $2n^{3/2}$、$2n^{3/2}$、$4n^2$、$4n^2$ 倍 $|T|^2$，相加不超过 $12n^2|T|^2$。对 $n^4$ 个分量取平方和开方即得正文所用的 $12n^4$ 这一非锐整体常数。

</div>

<div data-mb-solution="ch102-ex04-answer" data-mb-for="ch102-ex04">

**练习 102.4 解。** 写 $I(t)=\int |T|^2dV$、$J(t)=\int|\nabla T|^2dV$。各截面曲率绝对值不超过 $|T|$，故 $|R|\le n(n-1)|T|$。由 (102.8) 及体积元演化，
$$
 I'\le-2J+c\int|T|^3dV-\int R|T|^2dV
                  \le-2J+D I,\quad D=(c+n(n-1))K .
$$
其中 $c$ 是 (102.8) 的常数，Laplace 项积分为零。于是
$$
 (e^{-Dt}I)' \le-2e^{-Dt}J .
$$
先忽略右侧负项得 $I(t)\le e^{Dt}I(0)$，再积分保留它，得到 $2\int_0^t e^{-Ds}J(s)ds\le I(0)-e^{-Dt}I(t)\le I(0)$。使用 $D\ge0$，就有
$$
 \int_0^t\int_M|\nabla T|^2\,dV\,ds
         \le\tfrac12 e^{Dt} I(0).
$$
这里的曲率梯度是时间与空间的积分量，不表示每一时刻、每一点都有相同上界。

</div>

<div data-mb-solution="ch102-ex05-answer" data-mb-for="ch102-ex05">

**练习 102.5 解。** 令 $y=K^2(1-cKt/2)^{-2}$。求导给 $y'=cK^3(1-cKt/2)^{-3}=cy^{3/2}$，$y(0)=K^2$。在共同紧光滑时间段，$S=|T|^2,y\ge0$ 且有有限界，故 $b=c(S^{3/2}-y^{3/2})/(S-y)$（相等时以导数延拓）有界。$w=S-y$ 满足 $Lw\le bw$、$w(0)\le0$。取 $C>\sup b$，若 $e^{-Ct}w$ 获得正值，则在正时空最大点左端非负而右端 $(b-C)e^{-Ct}w$ 严格负，矛盾。得 $S\le y$，开平方即 (102.9)。

在 $g'(s)=Q g(s/Q)$ 下，$|T'|=Q^{-1}|T|$，四阶协变曲率乘 $Q$，连接不变，故 $\nabla T'$ 的平方范数由于五个逆度量乘 $Q^{-5}$ 而两份张量乘 $Q^2$，倍率为 $Q^{-3}$。$L'|T'|^2$ 也乘 $Q^{-3}$（$|T'|^2=Q^{-2}|T|^2$，时间与空间 Laplace 均再乘 $Q^{-1}$）。于是 (102.8) 各项同倍率，$K'=K/Q,\ s=Qt$ 使 (102.9) 的分母 $1-cK's/2=1-cKt/2$，同一常数成立。

</div>

## 第一百零三章

<div data-mb-solution="ch103-ex01-answer" data-mb-for="ch103-ex01">

**练习 103.1 解。** 取点的法正交标架，对协变导数的完整张量解释下，
$$
 \begin{aligned}
 ([\Delta,\nabla]A)_j
 &=\sum_a(\nabla_a\nabla_a\nabla_j A-\nabla_j\nabla_a\nabla_a A)\\
 &=\sum_a\nabla_a((\nabla_a\nabla_j-\nabla_j\nabla_a)A)
        +\sum_a((\nabla_a\nabla_j-\nabla_j\nabla_a)\nabla A)_a.
 \end{aligned}
$$
第一项的内层交换为 $T*A$，对其作 $\nabla_a$ 求导即得 $(\nabla T)*A+T*(\nabla A)$；第二项是曲率对 $\nabla A$ 的全部协变输入的作用，故为 $T*(\nabla A)$。因此缩并后含 $(\nabla T)*A$ 类型的项，除非曲率平行或有关缩并消失，否则不可直接省略。法标架仅使当前点的联络系数消失，并不消除协变导数交换产生的曲率项。

</div>

<div data-mb-solution="ch103-ex02-answer" data-mb-for="ch103-ex02">

**练习 103.2 解。** 由 (103.3)，$t^2cU_1\sqrt{U_2}\le c C_1 K^2t\sqrt{U_2}$。写成 $\sqrt{tU_2}\cdot(c C_1K^2\sqrt t)$，由 $(x-y/2)^2\ge0$ 得
$$
 c C_1 K^2t\sqrt{U_2}\le tU_2+\tfrac14 c^2 C_1^2 K^4t.
$$
因此在 $F_2$ 演化中，$tU_2$ 前的系数为 $3+ctK-2B$，其当 $tK\le1$、$B=c+2$ 时不超过 $3+c-2(c+2)=-c-1<0$。$U_1$ 前的系数为 $B+BctK-2A_2$，而 $A_2=B(c+1)$，故不超过 $B(1+c)-2B(c+1)=-B(c+1)<0$。这两个严格负的系数保证丢掉相应项得到所需上界时，方向不等式是正确的。

更具体地，这两个剩余系数的最大值分别为 $-(c+1)$ 和 $-B(c+1)$，故也可在 $LF_2$ 的耗散估计中保留相应负项；取上确界时才将其舍去。

</div>

<div data-mb-solution="ch103-ex03-answer" data-mb-for="ch103-ex03">

**练习 103.3 解。** 度量乘 $Q$ 后，Levi-Civita 联络不变，而全协变曲率张量 $T$ 乘 $Q$，因此其任何固定阶的协变导数作为协变张量也乘 $Q$。$\nabla^jT$ 总计有 $4+j$ 个协变输入，计算平方范数时每个逆度量乘 $Q^{-1}$，所以
$$
 |\nabla^jT'|^2=Q^{2-(4+j)}|\nabla^jT|^2
                =Q^{-2-j}|\nabla^jT|^2,\qquad
 |\nabla^jT'|=Q^{-1-j/2}|\nabla^jT|.
$$
特别地一阶倍率 $Q^{-3/2}$、二阶倍率 $Q^{-2}$。新曲率上界 $K'=K/Q$，新时间 $s=Qt$，因此 $K'^2/s^j=Q^{-2-j}K^2/t^j$，与上述平方范数倍率相同。而短时条件 $sK'\le1$ 恰等价于 $tK\le1$，故 (103.3)、(103.4) 在两种尺度上完全相容。

</div>

<div data-mb-solution="ch103-ex04-answer" data-mb-for="ch103-ex04">

**练习 103.4 解。** 从 $t=1/K$ 为新的零时刻，对长度 $1/K$ 的共同光滑时间段重用短时估计。其初值完整曲率仍不超过 $K$。在终点旧时间 $2/K$，
$$
 |\nabla T|^2\le C_1 K^3,\qquad
 |\nabla^2T|^2\le C_2 K^4.
$$
取平方根即 $|\nabla T|\le\sqrt{C_1}K^{3/2}$、$|\nabla^2T|\le\sqrt{C_2}K^2$。若把未重启的证明直接算到 $tK\le2$，即使所取 $A_1,B,A_2$ 的部分负项系数在这个特定范围还可保持非正，原证明的余项上界 $A_1cK^3t\le A_1cK^2$、$C_2'K^4t\le C_2'K^3$ 却不再成立，且二阶比较所引用的一阶短时常数本来只证明到 $K^{-1}$。因此不能未经调整保留原证明的全部常数。时间重启避免了这一问题。

事实上在较大的范围 $tK\le2$ 下，所列一阶的主要系数至多为 $-1$，二阶的两个主要系数分别至多为 $-1$ 和 $-B$，仍非正。真正不能沿用原常数的是余项的时间界与对一阶常数的引用范围。因此须重新估计这些项，或如本题采用时间重启。

</div>

<div data-mb-solution="ch103-ex05-answer" data-mb-for="ch103-ex05">

**练习 103.5 解。** 写 $I_2(t)=\int U_2\,dV$、$J_3(t)=\int U_3\,dV$、$V_*=\sup_{t\in[a,b]}\operatorname{Vol}(M,g(t))<\infty$。体积元演化及第三式 (103.2) 给
$$
 I_2'\le-2J_3+(c+n(n-1))K I_2+c\int U_1\sqrt{U_2}\,dV,
$$
因为 $|R|\le n(n-1)K$、$\int\Delta U_2=0$。由 (103.3)、(103.4) 在该时间段上的界，
$$
 I_2\le V_* C_2 K^2/a^2,\qquad
 \int U_1\sqrt{U_2}\,dV\le V_* C_1\sqrt{C_2}K^3/a^2.
$$
沿时间积分并舍去非负的 $I_2(b)$，得到
$$
 \int_a^b J_3(t)dt\le\frac{V_*}{2a^2}
 \left[C_2K^2+(b-a)K^3
       \big((c+n(n-1))C_2+cC_1\sqrt{C_2}\big)\right].
$$
所得是曲率三阶导数平方的时空积分界。积分控制允许较小区域中出现大的点值，故不能不经其他估计将其转化为 $|\nabla^3T|$ 的点态上界。

这里用的是各时刻的实际体积密度；对 $I_2$ 求导时已经计入 $-R U_2$ 项，不可把时间积分默认解释为固定背景体积的积分。

</div>

## 第一百零四章

<div data-mb-solution="ch104-ex01-answer" data-mb-for="ch104-ex01">

**练习 104.1 解。** 由前一章 $L\nabla^2T=T*\nabla^2T+\nabla T*\nabla T$。再作 $\nabla$ 并加上 $[L,\nabla](\nabla^2T)$ 产生的 $T*\nabla^3T+\nabla T*\nabla^2T$，各项归并成
$$
 L\nabla^3T=T*\nabla^3T+\nabla T*\nabla^2T .
$$
对七阶协变张量 $\nabla^3T$ 应用 (102.7)，利用 $|P|\le\sqrt n K$，得到存在维数常数 $c_3$ 使
$$
 LU_3\le-2U_4+c_3 K U_3+c_3\sqrt{U_1U_2U_3}.
$$
若按 (104.2) 写 $j=1,2$ 的两项和，实际上两个三重平方根形式相同，系数可由增大 $c_3$ 吸收；这不需要它们的确切系数一致。

</div>

<div data-mb-solution="ch104-ex02-answer" data-mb-for="ch104-ex02">

**练习 104.2 解。** 对某项 $1\le i<j$，已知 $U_i\le C_i K^2 t^{-i}$、$U_{j-i}\le C_{j-i}K^2t^{-(j-i)}$。因此
$$
 t^j\sqrt{U_j U_i U_{j-i}}
         \le\sqrt{C_i C_{j-i}}K^2 t^{j/2}\sqrt{U_j}.
$$
开始乘的是 $t^j$，低阶乘积开平方贡献 $t^{-j/2}$，两者合成 $t^{j/2}$。把 $t^{j/2}\sqrt{U_j}=\sqrt{t^{j-1}U_j}\sqrt t$ 分解，Young 给
$$
 d_j K^2t^{j/2}\sqrt{U_j}
   \le t^{j-1}U_j+\frac{d_j^2}{4}K^4 t .
$$
整个时间幂 $t$ 的来历是剩余的 $\sqrt t$ 平方，而不是假设 $U_j$ 有某种未知上界。对固定 $K$，余项在 $t\downarrow0$ 时趋零；在 $Kt\le1$ 下还可统一估计为常数乘 $K^3$。

</div>

<div data-mb-solution="ch104-ex03-answer" data-mb-for="ch104-ex03">

**练习 104.3 解。** 从 $a_3=1$ 向下递归，
$$
 a_2=\frac{5+c_3}{2},\qquad
 a_1=\frac{(4+c_2)(5+c_3)}4,\qquad
 a_0=\frac{(3+c_1)(4+c_2)(5+c_3)}8 .
$$
对 $j=3$，合系数 $(4+c_3)a_3-2a_2=-1=-a_3$；对 $j=2$，$(3+c_2)a_2-2a_1=-a_2$；对 $j=1$，$(2+c_1)a_1-2a_0=-a_1$。因这些权重均正，三个能量项的系数确实严格负。最高阶 $-2a_3t^3U_4$ 也非正；零阶剩余代数项则归入 (104.6) 的统一 $K^3$ 上界。

递推的有限乘积形式在此具体给出 $a_3=1$，$a_2=(3+c_3+2)/2$，依次向下乘 $(2+c_2+2)/2$ 与 $(1+c_1+2)/2$。因而所有权重在使用归纳估计之前即可固定。

</div>

<div data-mb-solution="ch104-ex04-answer" data-mb-for="ch104-ex04">

**练习 104.4 解。** 常倍度量下连接不变、协变四阶曲率张量乘 $Q$，所以 $(4+m)$ 阶协变张量 $\nabla^m T$ 也乘 $Q$。平方范数由 $4+m$ 个逆度量缩并，净倍率为
$$
 |\nabla^mT'|^2=Q^2 Q^{-(4+m)}|\nabla^mT|^2
                      =Q^{-(2+m)}|\nabla^mT|^2.
$$
新的曲率范数界 $K'=K/Q$，新时间 $s=Qt$，故 $\min(s,(K')^{-1})=Q\min(t,K^{-1})$。于是
$$
 \frac{(K')^2}{\min(s,(K')^{-1})^m}
  =Q^{-(2+m)}\frac{K^2}{\min(t,K^{-1})^m}.
$$
两边缩放倍率完全相等，与 (104.7) 中常数只依赖维数和阶数相容。平方范数的时间因子具有阶数 $m$ 的长度平方逆量纲。

</div>

<div data-mb-solution="ch104-ex05-answer" data-mb-for="ch104-ex05">

**练习 104.5 解。** 由 (104.1)，固定参数域中
$$
 \partial_s\nabla^mT
   =\Delta\nabla^mT+\sum_{j=0}^m\nabla^jT*\nabla^{m-j}T .
$$
粗 Laplace 是 $(m+2)$ 阶协变导数的缩并，故其范数至多 $\sqrt n|\nabla^{m+2}T|$。在第 104.4 节的归一化紧过去段，(104.8) 对每个固定阶数的平方导数提供维数阶数常数，因而取 $C_0=1$（$|T|\le1$）、将星乘常数统摄在 $c_m$ 后，
$$
 |\partial_s\nabla^m T|
 \le\sqrt{nC_{m+2}}+c_m\sum_{j=0}^m\sqrt{C_jC_{m-j}}.
$$
所以必须另外掌握第 $m+2$ 阶空间导数的上界；只有至 $m$ 阶反应项的控制还不足以估计时间求导。这一界以各时刻度量测量固定参数张量，尚未把不同流形的张量分量置入共同坐标。

在任一固定的 $m$ 下，$C_{m+2}$ 和有限和中的低阶常数都有统一界；这不要求存在一个与 $m$ 无关的全阶时间导数常数。

</div>

## 第一百零五章

<div data-mb-solution="ch105-ex01-answer" data-mb-for="ch105-ex01">

**练习 105.1 解。** 令 $L_0=(n-1)KT_*$，(105.2) 给 $g_0^{-1}g(t)$ 的特征值位于 $[e^{-2L_0},e^{2L_0}]$。对应的逆度量特征值也位于该区间。对固定协变 $k$ 阶张量的平方范数，每个分量的缩并含 $k$ 个逆度量因子，故
$$
 e^{-2kL_0}|Z|_{g_0}^2\le|Z|_{g(t)}^2\le e^{2kL_0}|Z|_{g_0}^2.
$$
开平方，得两个范数比的界为 $e^{\pm kL_0}$。因此同一个导数张量的已有范数界可改用固定度量测量。但是 $\nabla^t Z$ 和 $\nabla^0 Z$ 并非同一个张量，联络差 $A$ 产生的校正项在 (105.6) 中出现；必须另作联络导数控制，不能只靠范数比较来换导数算子。

类似地，对混合型张量的范数比较，逆变输入用度量，协变输入用逆度量；二者均满足同一双边指数，故总阶数决定所需倍率。

</div>

<div data-mb-solution="ch105-ex02-answer" data-mb-for="ch105-ex02">

**练习 105.2 解。** 由 $A^p{}_{ij}=\Gamma(g(t))^p{}_{ij}-\Gamma(g_0)^p{}_{ij}$，对协变二阶张量 $Z$，
$$
 (\nabla^0_i Z)_{jk}=(\nabla^t_i Z)_{jk}+A^p{}_{ij}Z_{pk}+A^p{}_{ik}Z_{jp}.
$$
再取 $\nabla^0_a$。在首项 $(\nabla^t_i Z)_{jk}$ 上，它现在是三阶协变张量，故
$$
 \begin{aligned}
 (\nabla^0_a\nabla^0_i Z)_{jk}
   ={}&(\nabla^t_a\nabla^t_i Z)_{jk}
      +A^p{}_{ai}(\nabla^t_p Z)_{jk}\\
     &+A^p{}_{aj}(\nabla^t_i Z)_{pk}
      +A^p{}_{ak}(\nabla^t_i Z)_{jp}\\
     &+(\nabla^0_aA^p{}_{ij})Z_{pk}
      +(\nabla^0_aA^p{}_{ik})Z_{jp}\\
     &+A^p{}_{ij}(\nabla^0_aZ)_{pk}
      +A^p{}_{ik}(\nabla^0_aZ)_{jp}.
 \end{aligned}
$$
代入首式处理末两项的 $\nabla^0Z$，得到 $(\nabla^t)^2 Z$ 加上 $A*\nabla^tZ$、$\nabla^0 A*Z$、$A*A*Z$ 的有限缩并，恰符合第 105.3 节所述阶数结构。没有二阶的固定 $A$ 导数出现于二阶的 $Z$ 校正式。

</div>

<div data-mb-solution="ch105-ex03-answer" data-mb-for="ch105-ex03">

**练习 105.3 解。** 由 $\partial_t A=C$，零阶 $C$ 的界及某个初始光滑时刻的 $A$ 值给零阶 $A$ 的界。用 (105.6)，$\nabla^0 C=\nabla^t C+A*C$，于是 $\nabla^0 C$ 有界，积分 $\partial_t\nabla^0A=\nabla^0C$ 控制 $A$ 的一阶固定导数。再展开 $(\nabla^0)^2C=(\nabla^t)^2C+A*\nabla^t C+\nabla^0A*C+A*A*C$，这些项已有界，故同样控制二阶固定 $A$ 导数。要继续到三阶，需要 $(\nabla^t)^3 C$ 的额外一致界；校正项至多只含二阶固定 $A$ 导数和二阶移动 $C$ 导数，已经有了。由 (105.3)，该新条件可从 $\nabla^t$ 的四阶 Ricci 导数界取得。

</div>

<div data-mb-solution="ch105-ex04-answer" data-mb-for="ch105-ex04">

**练习 105.4 解。** 取 $K_0>0$ 的统一上界（若实际为零也可选一个正数）。因 $t_i\uparrow T_*$，选某个 $t_i$ 使 $T_*-t_i<1/(cK_0)$。从 $t_i$ 重启 (102.9)，以 $K_0$ 作为初始曲率上界，则对所有 $s\in[t_i,T_*)$，
$$
 K(s)\le\frac{K_0}{1-cK_0(s-t_i)/2}\le2K_0.
$$
分母至少为 $1/2$，故较晚的整个连续区间有统一曲率界，而非只有离散时刻。在 $[0,t_i]$ 上原流光滑且紧时空域给出曲率上界，合起来满足 (105.1)。于是本章的延拓判据可将它延伸越过 $T_*$。如果没有从某个离散时刻重启曲率比较，原始时间列上的有界性并不直接保证两个时刻之间无尖峰。

若将来要直接检查一个初值时刻是否足够接近端点，条件 $T_*-t_i<1/(cK_0)$ 已是显式充分条件；无需整列时刻上的曲率值均参加比较，只须选满足这一条件的一个。

</div>

<div data-mb-solution="ch105-ex05-answer" data-mb-for="ch105-ex05">

**练习 105.5 解。** 初始圆半径 $r_0$，圆球 Ricci 流 $r(t)^2=r_0^2-2(n-1)t$，最大光滑时间 $T_*=r_0^2/[2(n-1)]$。在任意 $t<T_*$，常截面曲率为 $1/r(t)^2$，由练习 102.1，$K(t)=\sqrt{2n(n-1)}/r(t)^2$。所以
$$
 K(t)(T_*-t)
    =\frac{\sqrt{2n(n-1)}}{2(n-1)},
$$
为固定严格正常数。这实现 $K(t)$ 按剩余时间的倒数增长。相比之下 (105.8) 的 $2/c$ 来自完整曲率二次缩并的维数上界及标量比较，没有对这些组合的最佳常数作优化；它证明必要的量级及某个正系数，而不要求在圆球上达到等号。

</div>

## 第一百零六章

<div data-mb-solution="ch106-ex01-answer" data-mb-for="ch106-ex01">

**练习 106.1 解。** 在区间内部写 $f=wz$，$w=\sin(\pi t/L)$。展开
$$
 (f')^2-\frac{\pi^2}{L^2}f^2
   = w^2(z')^2+2w w'zz'
                      +((w')^2+w w'')z^2
   = w^2(z')^2+\frac d{dt}(w w' z^2),
$$
其中 $w''=-(\pi/L)^2w$。因 $f$ 两端光滑消失、$w$ 两端皆一阶消失，$z$ 连续延拓且光滑，积分边界项为零，即得 (106.3)。等号当且仅当 $z'$ 在内部处处为零（那里 $w>0$），故 $f$ 为常数乘 $w$，包括零函数。对向量场用平行正交标架的每个分量分别计算，若整体 Poincaré 不等式取等，则每个分量都必须是常数乘同一正弦函数，故场为 $\sin(\pi t/L)$ 乘某个平行向量场。

</div>

<div data-mb-solution="ch106-ex02-answer" data-mb-for="ch106-ex02">

**练习 106.2 解。** 在 $L=\pi/\sqrt\Lambda$ 的情况下，(106.2) 与 (106.3) 给
$$
 0=I(J,J)\ge\int_0^L(|D_tJ|^2-\Lambda|J|^2)dt\ge0 .
$$
故两个不等式均取等。第一个余量的被积函数

由 Jacobi 方程，沿切向的系数是满足两端为零的仿射函数，故也可先直接排除切向分量。此处余量的等号不仅给相应截面曲率为 $\Lambda$；结合场的形式还给 $R^M(E,\dot\gamma)\dot\gamma=\Lambda E$ 于内部（温和地由 $D_t^2J=-\Lambda J$ 和 Jacobi 方程推出），但并不控制其余法向方向。
$\Lambda|J|^2-\langle R^M(J,\dot\gamma)\dot\gamma,J\rangle$ 连续非负，因其积分为零而处处为零；第二个取等由练习 106.1 给 $J(t)=\sin(\pi t/L)E(t)$，$E$ 为非零平行向量场。又因为 $\Lambda>0$，而曲率内积至多为 $\Lambda|J^\perp|^2$，余量取零迫使切向分量消失。故在内部 $J\ne0$ 处，径向二平面 $(J,\dot\gamma)$ 的截面曲率等于 $\Lambda$。该结论是这一共轭方向的锐性，不自动推出其余方向也取等。

</div>

<div data-mb-solution="ch106-ex03-answer" data-mb-for="ch106-ex03">

**练习 106.3 解。** 平坦环面是 Euclidean 空间关于格子 $\bigoplus_i L_i\mathbb Z$ 的商。指数映射在覆盖空间上为平移，其微分不退化，故所有点的共轭半径均为无穷。令 $L_{\min}=\min_iL_i$；两个范数严格小于 $L_{\min}/2$ 的向量若取商后相等，其差是格子向量且范数严格小于 $L_{\min}$，只能为零。因此在这一开切球上单射；取最短周长方向的相反向量 $\pm (L_{\min}/2)e_i$ 则映至同一点，所以更大半径失去单射。即
$$
 \operatorname{inj}_g(p)=\tfrac12 L_{\min}.
$$
当某一 $L_i=\epsilon\downarrow0$ 而其余周长固定时，曲率及所有导数均为零，共轭半径依旧无穷，但注入半径趋零。由练习 98.5，固定半径球的归一化体积比也可趋零，故共轭半径控制并不能排除塌缩。

在短周期方向，长度恰为 $L_{\min}/2$ 的相反初速度向量已经产生最短路径竞争，但开切球的内部仍单射。指数映射微分在所有向量处非退化，因此这个切割机制与共轭点完全不同。

</div>

<div data-mb-solution="ch106-ex04-answer" data-mb-for="ch106-ex04">

**练习 106.4 解。** 常数倍乘不改变 Levi-Civita 联络，故指数映射作为同一切空间上的函数不变（初速度是切向量，不随单位速度的选择而改变）。新度量给 $|v|_{ag}=\sqrt a|v|_g$，故新切空间半径 $r'$ 的开球恰为原度量半径 $r'/\sqrt a$ 的开球，其上指数映射的微分同胚性质等价。取允许半径上确界即得 $\operatorname{inj}_{ag}(p)=\sqrt a\,\operatorname{inj}_g(p)$，无穷情形亦成立。

若原 $B_g(p,r)$ 满足 $|K_g|\le r^{-2}$、体积至少 $v_0r^n$，改用 $g'=r^{-2}g$，对应单位球的截面曲率乘 $r^2$ 后不超过一，体积乘 $r^{-n}$ 后至少为 $v_0$。局部注入半径定理给 $\operatorname{inj}_{g'}(p)\ge i_0(n,v_0)$，再用上面的缩放公式得到原注入半径 $\ge r\,i_0(n,v_0)$。

</div>

<div data-mb-solution="ch106-ex05-answer" data-mb-for="ch106-ex05">

**练习 106.5 解。** 当 $n=3$，$\rho_*=[3(3-1)]^{-1/2}=1/\sqrt6$。归一化流的完整曲率范数不超过一，故 $|\operatorname{Sec}_{g_i}|\le1\le\rho_*^{-2}=6$；且 (101.5) 在该半径给 $V(B(y,\rho_*))\ge\kappa\rho_*^3$。应用 (106.5) 得 $\operatorname{inj}_{g_i(s)}(y)\ge i_0(3,\kappa)/\sqrt6$。由 $g_i(s)=Q_i g(t_i+s/Q_i)$ 及练习 106.4，旧时刻的注入半径满足
$$
 \operatorname{inj}_{g(t_i+s/Q_i)}(y)
               \ge\frac{i_0(3,\kappa)}{\sqrt{6Q_i}} .
$$
该下界在旧度量中可随曲率尺度趋零，但放大后保持统一正值。

</div>

## 第一百零七章

<div data-mb-solution="ch107-ex01-answer" data-mb-for="ch107-ex01">

**练习 107.1 解。** 原流定义在紧致无边界连通的 $n$ 维流形上，常数度量缩放保持完备性、连通性及维数。在时间零，(101.4) 给统一的 $|\operatorname{Rm}|\le1$，(104.8) 控制每阶曲率导数范数，(106.6) 给基点乃至所有点的统一注入半径下界。因此带基点静态光滑紧性定理的假设均满足。第100章的有限网论证只证明固定闭球的度量预紧性，并未提供极限流形的光滑结构、跨流形光滑嵌入或度量导数收敛，故不能直接用于 Ricci 流方程的微分意义取极限。

</div>

<div data-mb-solution="ch107-ex02-answer" data-mb-for="ch107-ex02">

**练习 107.2 解。** 在固定紧时空域内，(107.1) 的度量可比性和移动 Ricci 导数界使 $C_i$ 以及 $\nabla^{i,s}C_i$ 在背景范数下统一有界。由 $\partial_s A_i=C_i$，从时间零向过去积分，
$$
 \sup_{s\in[-A,0]}\|A_i(s)\|
      \le\|A_i(0)\|+A\sup_{s\in[-A,0]}\|C_i(s)\|.
$$
时间零的静态 $C^\infty$ 收敛保证右端与 $i$ 无关。然后 $\nabla^0 C_i=\nabla^{i,s}C_i+A_i*C_i$，各项已统一有界，再积分 $\partial_s\nabla^0A_i=\nabla^0 C_i$，得到
$$
 \sup_{s\in[-A,0]}\|\nabla^0 A_i(s)\|
       \le\|\nabla^0A_i(0)\|
                                  +A\sup_{s\in[-A,0]}\|\nabla^0 C_i(s)\|.
$$
若没有时间零的固定背景一阶导数界，积分只控制“变化量”，无法排除已经存在的大初始值。更高阶归纳同样需要相应初时固定导数界；幸而静态光滑收敛提供了所有这些条件，而非只给度量的 $C^0$ 接近。

这里的积分在固定的 $(x,s)$ 参数域中使用背景联络，因此 $\partial_s$ 与 $(\nabla^0)^m$ 可交换。原移动联络与时间导数并不能未经变分公式直接交换。

</div>

<div data-mb-solution="ch107-ex03-answer" data-mb-for="ch107-ex03">

**练习 107.3 解。** 固定坐标中 Ricci 流为 $\partial_s h_i=\mathcal P(h_i,\partial_xh_i,\partial_x^2h_i)$，其中 $\mathcal P$ 在正定度量开集上光滑，并由逆度量及这些导数组成。所有空间导数与逆度量一致有界，故 $\partial_s h_i$ 以及其任意固定空间导数有一致界。继续求时间导数时，每一项的时间导数可再次用原方程或已求出的较低时间阶表达式替换，所以第 $m$ 个时间导数为度量与至多 $2m$ 阶空间导数的光滑表达式，再求固定空间阶数 $k$ 时最多需要空间 $2m+k$ 阶导数。由于每阶都有一致界，得到任意固定混合导数的界；取下一阶还给前一阶的局部等度连续性。这里时间参数 $s$ 在各编号上共享，比较映射不随时间变化，所以拉回保持纯 Ricci 流方程，没有由不同时间重参数化引入的额外生成向量场项。

</div>

<div data-mb-solution="ch107-ex04-answer" data-mb-for="ch107-ex04">

**练习 107.4 解。** 对任意分段光滑曲线，其 $h$ 长度介于 $\sqrt c$ 倍 $g$ 长度与 $\sqrt C$ 倍 $g$ 长度之间，取连接同样两点的路径集合的下确界得
$$
 \sqrt c\,d_g(y,z)\le d_h(y,z)\le\sqrt C\,d_g(y,z).
$$
故任一 $d_h$-Cauchy 序列也是 $d_g$-Cauchy，完备性给 $d_g$ 极限，第二个距离上界确保它也是 $d_h$ 极限。因此 $h$ 完备。对极限流使用 (107.6)，在每个固定 $s$ 中 $c=e^{-2(n-1)|s|}>0$、$C=e^{2(n-1)|s|}<\infty$，而 $g_\infty^0$ 完备，因此所有 $g_\infty(s)$ 也完备。并不需要这两个常数在无穷远过去的所有时间上同时有统一正界，因为完备性是逐个时间切片的结论。

从度量完备性回到测地完备性还可直接使用 Hopf–Rinow 定理；同一流形的双边距离比较保证两种距离诱导相同拓扑。

</div>

<div data-mb-solution="ch107-ex05-answer" data-mb-for="ch107-ex05">

**练习 107.5 解。** 由于 $Q_i t_i\to\infty$，任意固定过去区间最终都在正规化定义域中；完整曲率范数、不塌缩、注入半径与各阶曲率导数控制允许静态光滑紧性和第107章的时空对角论证。因此极限存在于 $(-\infty,0]$，按 (107.6) 每个切片完备，并且正规化基点的完整曲率范数在时间零恰为一，故非平坦。然而这些结论只是曲率上界、正则性、时间范围和基点尺度的信息。梯度收缩孤子另需要存在势函数 $f$ 使 $\operatorname{Ric}+\nabla^2 f=\lambda g$（$\lambda>0$），或者由合适极限熵量的精确等号推出相应方程。Type I 上界只是给一个爆破增长上限，及 $Q_i(T-t_i)\le C$ 的新未来时间范围；它不直接提供势函数或等号。因此本章的紧性证明不能代替证明 Type I 切流是收缩孤子的独立刚性论证。

</div>

## 第一百零八章

<div data-mb-solution="ch108-ex01-answer" data-mb-for="ch108-ex01">

**练习 108.1 解。** 在源坐标 $x^i$ 中，$d\phi(\partial_i)=\partial_i\phi^\alpha\,\partial_{y^\alpha}$。拉回连接给
$$
 (\bar\nabla^\phi_i d\phi(\partial_j))^\alpha
   =\partial_{ij}\phi^\alpha
       +\Gamma(\bar g)^\alpha_{\beta\gamma}(\phi)\,
                                    \partial_i\phi^\beta\partial_j\phi^\gamma .
$$
减去源的联络修正 $d\phi(\nabla_i^g\partial_j)$，并与 $g^{ij}$ 缩并即得 (108.1)。令固定度量下的变分速度为 $V$，由目标联络无挠，$\partial_a d\phi(e_i)$ 的协变变分等于 $\bar\nabla^\phi_{e_i}V$，故
$$
 \frac d{da}\frac12\int\sum_i|d\phi(e_i)|^2dV_g
      =\int\sum_i\langle\bar\nabla^\phi_{e_i}V,d\phi(e_i)\rangle dV_g.
$$
在一点的法正交标架中，定义 $J_i=\langle V,d\phi(e_i)\rangle$ 为一形式分量。其散度为上式被积函数加上
$\langle V,\sum_i(\nabla d\phi)(e_i,e_i)\rangle$。对闭流形积分散度为零，即得 (108.2) 的负张力场变分公式。

</div>

<div data-mb-solution="ch108-ex02-answer" data-mb-for="ch108-ex02">

**练习 108.2 解。** 由共形联络公式，
$$
 \Gamma(g)^k_{ij}-\Gamma(\bar g)^k_{ij}
       =\delta_i^k u_j+\delta_j^k u_i-\bar g_{ij}\bar g^{k\ell}u_\ell.
$$
以 $g^{ij}=e^{-2u}\bar g^{ij}$ 缩并，得到
$$
 W(g)=(2-n)e^{-2u}\bar\nabla u=(2-n)\nabla_g u.
$$
由 (108.3)，$\mathcal T_{g,\bar g}(\mathrm{id})=(n-2)\nabla_g u$。若 $n=2$，这一项恒零，不要求 $u$ 常值；若 $n>2$，除非 $u$ 在连通分支上恒为常数，否则一般在一些点非零。这正体现二维共形变化在恒等调和映射中的特殊消项。

</div>

<div data-mb-solution="ch108-ex03-answer" data-mb-for="ch108-ex03">

**练习 108.3 解。** 等距微分同胚把源 Levi-Civita 联络与目标联络对应，故任意 $X,Y$ 有 $\bar\nabla^\phi_Xd\phi(Y)=d\phi(\nabla^g_XY)$。所以 $\nabla d\phi=0$，取迹即 $\mathcal T=0$。对 (108.4)，如果 $F$ 是源的等距变换，它只改变用于取迹的源正交基，保持其正交单位性质，并自然地搬运源联络；原来 $\psi$ 的二阶微分就相应地在新的正交基中评价。因此等价关系完全由 $F$ 的等距性质保证，$\psi$ 本身可以是任意光滑映射，甚至常值映射。

</div>

<div data-mb-solution="ch108-ex04-answer" data-mb-for="ch108-ex04">

**练习 108.4 解。** 在平坦圆周的实线覆盖坐标中，源和目标的 Christoffel 系数都为零，张力公式变为 $\partial_{xx}\phi$。以同一覆盖度数一的代表函数求解，
$$
 \phi_t(x)=x+\epsilon e^{-t}\sin x,\qquad
 \partial_t\phi_t=-\epsilon e^{-t}\sin x=\partial_{xx}\phi_t .
$$
它满足 $\phi_t(x+2\pi)=\phi_t(x)+2\pi$，所以确实诱导圆周映射。又 $\partial_x\phi_t=1+\epsilon e^{-t}\cos x\ge1-\epsilon>0$，在全部非负时刻处处严格单调，且覆盖周期内前进总长度为 $2\pi$，故诱导单射满射的光滑微分同胚。该实例初值并非恒等映射，但同样有长期可逆性；这是特殊显式模型的性质，不意味着一般映射热流可以无限时保持可逆。

在此显式模型中，$\phi_t\to\mathrm{id}$ 于每个固定阶数的 $C^k$ 范数，且偏离恒等映射的部分为 $\epsilon e^{-t}\sin x$。这可直接由各阶空间导数的幅度计算，不需要一般映射热流的长期收敛定理。

</div>

<div data-mb-solution="ch108-ex05-answer" data-mb-for="ch108-ex05">

**练习 108.5 解。** $\widetilde g=(\phi_t^{-1})^*g$ 意味着 $g=\phi_t^*\widetilde g$，所以 $\phi_t$ 是从源 $(M,g)$ 到目标坐标中的 $(M,\widetilde g)$ 的等距映射。把 $\phi_t$ 视为恒等映射 $(M,\widetilde g)\to(M,\bar g)$ 与这条等距映射的复合，(108.4) 与 (108.3) 给
$\partial_t\phi_t=-W(\widetilde g)\circ\phi_t$，故生成向量场 $Y=-W(\widetilde g)$。再对 $g=\phi_t^*\widetilde g$ 求导，
$$
 -2\operatorname{Ric}_g
  =\phi_t^*(\partial_t\widetilde g+\mathcal L_Y\widetilde g).
$$
将关系移至目标坐标，得到 $\partial_t\widetilde g=-2\operatorname{Ric}_{\widetilde g}-\mathcal L_Y\widetilde g=-2\operatorname{Ric}_{\widetilde g}+\mathcal L_W\widetilde g$。故生成向量场为负的 $W$，而推送度量方程中的 Lie 项为正。由于推送度量在目标位置测量源度量，必须使用逆映射的拉回，而非将同一 $\phi_t$ 作用于源度量。

</div>

## 第一百零九章

<div data-mb-solution="ch109-ex01-answer" data-mb-for="ch109-ex01">

**练习 109.1 解。** 直接展开右端，
$$
 -h_1^{-1}(h_1-h_2)h_2^{-1}
       =-h_2^{-1}+h_1^{-1}=h_1^{-1}-h_2^{-1}.
$$
在固定背景正交坐标中，若 $h_1,h_2\ge\lambda\bar g$，则两个逆矩阵的算子范数均不超过 $\lambda^{-1}$。用矩阵乘积关于 Frobenius 范数的估计，
$$
 |h_1^{-1}-h_2^{-1}|_{\bar g}
       \le \lambda^{-2}|u|_{\bar g}.
$$
此系数由公共时间区间上的统一正定下界决定，因此逆矩阵差在 (109.2) 中给出作用于 $u$ 的有界线性项。

</div>

<div data-mb-solution="ch109-ex02-answer" data-mb-for="ch109-ex02">

**练习 109.2 解。** 即便 $E(0)$ 不为零，差方程和背景度量上的积分分部仍给 (109.4)。因此 $(e^{-C't}E)' \le0$，从而
$$
 \|h_1(t)-h_2(t)\|_{L^2(\bar g)}^2
      \le e^{C't}\|h_1(0)-h_2(0)\|_{L^2(\bar g)}^2 .
$$
取平方根给范数差至多乘 $e^{C't/2}$。常数 $C'$ 来自 $h_1$ 的主矩阵的统一椭圆界、主系数的一阶导数及低阶差分系数界；后者包含两个光滑度量及它们空间导数（包括 (109.2) 的 $\bar\nabla^2h_2$）。因此这个估计是已知解之间的稳定性比较，不是仅凭两个差的初始 $L^2$ 大小就能预先给所有可能流同一个 $C'$ 的断言。

若保留原耗散项，还有 $\lambda\int_0^t e^{-C's}D(s)ds\le E(0)$，故控制来自同一时段的完整差能量不等式，而非单纯的点态矩阵估计。

</div>

<div data-mb-solution="ch109-ex03-answer" data-mb-for="ch109-ex03">

**练习 109.3 解。** 固定任意参数点 $x$，曲线 $y_i(t)=\phi_i(t,x)$ 都满足
$$
 y_i'(t)=-W(\widetilde g(t))(y_i(t)),\qquad y_i(0)=x
$$
（若两者的相同初值为其他映射，初点取该映射的公共像。）给定 $\widetilde g$ 光滑，$-W(\widetilde g(t))$ 是已知光滑时间依赖向量场，在局部坐标中对空间变量一致局部 Lipschitz。常微分方程唯一性保证两积分曲线在公共定义域内相同。由参数点 $x$ 的任意性得 $\phi_1=\phi_2$。修正度量由严格抛物系统确定；相应映射则由该度量确定的向量场的常微分方程恢复。

</div>

<div data-mb-solution="ch109-ex04-answer" data-mb-for="ch109-ex04">

**练习 109.4 解。** 对 $i=1,2$，由初始等距性 $\psi_i^*g_0=g_0$，且时间不变的 $\psi_i$ 将 Ricci 流拉回为另一 Ricci 流。唯一性 (109.5) 给 $\psi_i^*g(t)=g(t)$ 在全部公共光滑时刻。复合也为等距，因为 $(\psi_1\circ\psi_2)^*g=\psi_2^*(\psi_1^*g)=\psi_2^*g=g$，逆映射同样满足。这个推论给初始等距群到后续等距群的包含，却没有把后续任意一个新等距映射向前或向初时传播的论证。要排除新的对称性，还需其他的后向唯一性或刚性结果，本章的普通正向唯一性并未提供它们。

</div>

<div data-mb-solution="ch109-ex05-answer" data-mb-for="ch109-ex05">

**练习 109.5 解。** 令 $r_h$ 为归一化度量的空间平均标量曲率。由定义 $dt/ds=c>0$、$c'/c=-2r_h/n$。于是
$$
 \begin{aligned}
 \partial_t g
 &=\frac1c\partial_s(c h)
   =\frac{c'}{c}h+\partial_s h\\
 &=-\frac{2r_h}{n}h-2\operatorname{Ric}_h+\frac{2r_h}{n}h
   =-2\operatorname{Ric}_{c h}.
 \end{aligned}
$$
最后一步使用常数空间缩放时协变 Ricci 张量不变。若 $h(0)=g_0$ 是 Einstein，$\operatorname{Ric}_{g_0}=\lambda g_0$，则 $h(s)=g_0$ 本身是一条归一化解，$r_h=n\lambda$，所以 $c(s)=e^{-2\lambda s}$。当 $\lambda\ne0$，

归一化系统的唯一性已在 109.4 节由普通 Ricci 流的唯一性及反向时间变换推出，故从该 Einstein 初值出发的任一归一化解均与上述静止解相同。
$$
 t(s)=\frac{1-e^{-2\lambda s}}{2\lambda},\qquad c(s)=1-2\lambda t(s).
$$
$\lambda=0$ 时 $c=1,\ t=s$，同一缩放公式平凡成立。因此 $g(t)=(1-2\lambda t)g_0$，吻合第86章所给的普通 Ricci 流模型。

</div>

## 第一百一十章

<div data-mb-solution="ch110-ex01-answer" data-mb-for="ch110-ex01">

**练习 110.1 解。** 如果归一测试列有 $\mathscr F(u_j)\le M$，则由 (110.2)，
$$
 4\tau E_j-\frac n2\log(C_S(1+E_j))\le M+\tau A.
$$
在固定 $\tau>0$ 时，左侧随 $E_j\to\infty$ 趋于正无穷，因而 $E_j$ 有统一有限上界。再加上归一条件 $\|u_j\|_2=1$，便得到 $H^1$ 界。但是该论证的主导线性因子为 $4\tau$；若 $\tau\downarrow0$，它可以变得任意小。例如第98章中优化 $\tau(E+1)=z$ 时，固定正的 $z$ 对应的 $E=z/\tau-1$ 本来就可趋于无穷。因此固定尺度的极小函数紧性不等于跨全部小尺度的统一梯度紧性。

更明确地，对任意固定梯度上限 $L$，仅由 (110.2) 无法排除 $E=\tau^{-1}$：其右端为 $4-\tau A-\frac n2\log(C_S(1+\tau^{-1}))$，当 $\tau\downarrow0$ 时趋于负无穷，同时 $E>L$ 最终成立。此为证明工具的局限，不是声称任一给定极小序列必具有该梯度。

</div>

<div data-mb-solution="ch110-ex02-answer" data-mb-for="ch110-ex02">

**练习 110.2 解。** 令 $F(z)=z^2\log z^2$（$F(0)=0$）、$F_B(z)=F(\min(z,B))$。固定 $B>1$，$F_B$ 有界连续，故 $\int F_B(u_j)\to\int F_B(u)$。取 $2<q<p$，则对 $z>B$ 有 $|F(z)|\le C_q z^q$，所以
$$
 \int_{\{u_j>B\}} |F(u_j)|\,dV
    \le C_q B^{q-p}\int u_j^p\,dV.
$$
截断值造成的另一个误差项为
$$
 |F(B)|\,\operatorname{Vol}\{u_j>B\}
      \le C_q B^q\, B^{-p}\int u_j^p\,dV ,
$$
同样至多为常数乘 $B^{q-p}$。故 $\int|F(u_j)-F_B(u_j)|$ 一致趋零。由几乎处处收敛及 Fatou 引理，极限 $u$ 也具有相应 $L^p$ 界，故同样的两项估计适用于 $u$。先令 $j\to\infty$，再令 $B\to\infty$，即得 (110.3)。第二项来自截断后的常数函数值在尾部集合上的积分。

</div>

<div data-mb-solution="ch110-ex03-answer" data-mb-for="ch110-ex03">

**练习 110.3 解。** 设 $\|u\|_2=1$，则 $\frac d{d\epsilon}\|u+\epsilon v\|_2|_0=\langle u,v\rangle_2$，所以归一变分方向为 $v-u\langle u,v\rangle_2$。将 (110.1) 对未归一函数先求导再除以二，得到
$$
 \mathscr D(v)=4\tau\int\langle\nabla u,\nabla v\rangle
      +\tau\int Ruv-\int u(\log u^2+1)v .
$$
实际归一变分导数为零，故 $\mathscr D(v)=\mathscr D(u)\langle u,v\rangle_2$。由 $\|u\|_2=1$ 和极小值定义，$\mathscr D(u)=\mathscr F(u)-1=\lambda_\tau-1$。分部积分的弱方程于是为
$$
 -4\tau\Delta u+\tau Ru-u(\log u^2+1)
                            =(\lambda_\tau-1)u.
$$
两边同时加上 $u$，得到 (110.4) 的乘子 $\lambda_\tau$。原方程中出现的两个 $-1$ 分别来自熵被积函数导数和归一约束，移项后恰相消。

</div>

<div data-mb-solution="ch110-ex04-answer" data-mb-for="ch110-ex04">

**练习 110.4 解。** 给定 $n=6,\ p_0=3,\ \epsilon=1/4$，有 $q_0=3/(5/4)=12/5<3=n/2$，故第一轮 $W^{2,q_0}$ 嵌入指数
$$
 p_1=\frac{6(12/5)}{6-2(12/5)}=\frac{72/5}{6/5}=12 .
$$
下一轮 $q_1=12/(5/4)=48/5>3$，因此由第二轮椭圆正则性和 Sobolev 嵌入得到某个正 Hölder 指数的连续性。最初的 $H^1$ 嵌入在六维只给 $L^3$，它不蕴含连续性；必须用极小方程的特殊非线性增长和二阶椭圆正则性向上迭代。

所需嵌入是 $W^{2,12/5}\hookrightarrow L^{12}$，并非直接由 $H^1\hookrightarrow L^\infty$；第二步 $q_1=48/5>n/2$ 可取任意 $0<\beta<1$ 的 Hölder 指数，因为此时 $2-n/q_1=11/8>1$。这里只用较弱的连续性结论，足以进入后面的 Schauder 提升。

</div>

<div data-mb-solution="ch110-ex05-answer" data-mb-for="ch110-ex05">

**练习 110.5 解。** 在 $0<z\le B$，$F(z)=z\log z^2$ 的导数为 $2\log z+2$。对 $0\le a<b\le B$、$d=b-a$，若 $d$ 不小，可由函数在紧区间有界并调整常数控制；若 $d$ 小，积分导数绝对值，其中远离零部分有固定界，靠近零部分的 $|\log z|$ 单调下降，故长度 $d$ 的最大相应积分至多
$$
 \int_0^d|\log z|\,dz=d(1+|\log d|).
$$
因此 $|F(b)-F(a)|\le C_B d(1+|\log d|)\le C_{B,\gamma}d^\gamma$，因为对 $\gamma<1$，$d^{1-\gamma}(1+|\log d|)$ 在有限正区间有界且趋零于零点。反之，$|F(z)-F(0)|/z=|\log z^2|\to\infty$，故零点不是 Lipschitz 点。这既说明 Hölder 正则性能够用于获得经典二阶解，又说明不能把含 $\log u^2$ 的系数视为零点附近有界的线性系数，因而需要下一章的另外正性论证。

</div>

## 第一百一十一章

<div data-mb-solution="ch111-ex01-answer" data-mb-for="ch111-ex01">

**练习 111.1 解。** 对 $z>0$，$F'(z)=A-a(1+\log z)$，所以当 $z\le\eta<e^{-2}$ 时 $1+\log z<-1$，$F'(z)>0$。因 $z\log z\to0$ 于零点，取 $F(0)=0$ 后在整个 $[0,\eta]$ 严格递增。另一方面 $F(z)/z=A-a\log z\to+\infty$ 在零点。严格单调性是在环域假设 $u-v<0$ 的最小点上产生 $F(u)-F(v)<0$ 的关键；系数发散则说明通常有界零阶线性系数的强最大值原理不能直接应用于将该方程除以 $u$ 的形式。

</div>

<div data-mb-solution="ch111-ex02-answer" data-mb-for="ch111-ex02">

**练习 111.2 解。** 令 $d=R-r$，$d'=-1$，则 $\log v=\log\epsilon-B/d$，故
$$
 \frac{v'}v=-B d^{-2},\quad
 \frac{v''}v=(\log v)''+((\log v)')^2
                           =-2B d^{-3}+B^2 d^{-4}.
$$
在正常环域上，$|\nabla r|=1$ 及 $|\Delta r|\le C$ 给
$$
 d^4\frac{\Delta v}{v}\ge B^2-2Bd-CBd^2.
$$
而 $d^4 F(v)/v=(A-a\log\epsilon)d^4+aBd^3$。对 $0<d\le D$，(111.3) 保证前一个下界严格大于后一个上界，故 $\Delta v>F(v)$。屏障在环域内部严格正，但在外边界 $v\to0$，因此即使对原解外边界没有正下界，只知道 $u\ge0$，也能满足比较所需的边界次序。由此把内球上的局部正值传播到外边界以前的整个开球。

若设内球上的 $\min u\ge\epsilon$，则其边界上 $v\le\epsilon\le u$；外边界上 $v=0\le u$。若闭环域上 $u-v$ 为负，必存在负内点极小值，此时 $0\le u<v\le\eta$，所以严格单调性给出 $\Delta(u-v)<F(u)-F(v)<0$，与内点极小值矛盾。

</div>

<div data-mb-solution="ch111-ex03-answer" data-mb-for="ch111-ex03">

**练习 111.3 解。** 由 $u=(4\pi\tau)^{-n/4}e^{-f/2}$，固定度量和尺度时
$$
 \frac{\Delta u}{u}=-\frac12\Delta f+\frac14|\nabla f|^2,\qquad
 -\log u^2=f+\frac n2\log(4\pi\tau).
$$
将 (110.4) 除以 $u$ 后代入，利用 $\lambda_\tau=\mu(g,\tau)+\frac n2\log(4\pi\tau)+n$，消去尺度对数，得
$$
 2\tau\Delta f-\tau|\nabla f|^2+\tau R+f-n=\mu(g,\tau).
$$
若另知 (111.5)，取其迹得 $\Delta f+R=n/(2\tau)$。再代入上式化为
$$
 \tau\Delta f-\tau|\nabla f|^2+f-n/2=\mu(g,\tau).
$$
标量 Euler 方程源于固定度量的密度极小性，而上述化简进一步使用了孤子张量方程的迹关系，后者并非仅由密度极小性推出。

</div>

<div data-mb-solution="ch111-ex04-answer" data-mb-for="ch111-ex04">

**练习 111.4 解。** 任一晚端正光滑极小者都有 $\mathcal W_2=\mu_2$。将其密度向早端正光滑延拓，归一性由共轭热方程保持。则 $\mu_1\le\mathcal W_1\le\mathcal W_2=\mu_2=\mu_1$，所以两个不等式必须取等，整个区间内非负的平方耗散积分为零。正权和光滑性得到 $\operatorname{Ric}+\nabla^2 f-g/(2\tau)=0$。此推导未比较两个不同的晚端极小者，因此无须事先知道极小者唯一。由 $\partial_tg=-g/\tau+2\nabla^2 f$ 及 $\psi_t$ 的生成场 $-\nabla f$，得到
$$
 \partial_t(\psi_t^*g)=-\tau(t)^{-1}\psi_t^*g.
$$
因 $\tau'=-1$，解这个线性方程得倍数 $\exp(-\int_{t_1}^t ds/\tau(s))=\tau(t)/\tau(t_1)$，即 (111.6)。

该积分也可直接由 $d(\log\tau)/dt=-1/\tau$ 计算。因此从 $t_1$ 到 $t$ 的缩放因子为 $\tau(t)/\tau(t_1)>0$；其逆映射形式与 (111.6) 等价，且无须假设终点极小密度唯一。

</div>

<div data-mb-solution="ch111-ex05-answer" data-mb-for="ch111-ex05">

**练习 111.5 解。** 写 $c(t)=1-2\lambda t>0$。Einstein 缩放解为 $g(t)=c(t)g_0$，并且 $\tau(t)=c(t)/(2\lambda)=c(t)\tau(0)$。第47章的尺度不变性直接给
$$
 \mu(g(t),\tau(t))=\mu(c(t)g_0,c(t)\tau(0))
                                 =\mu(g_0,\tau(0)).
$$
由本章熵等号，存在正光滑极小密度所对应的势满足 $\operatorname{Ric}_{g(t)}+\nabla^2 f=g(t)/(2\tau(t))$。而在该模型上
$\operatorname{Ric}_{g(t)}=(\lambda/c(t))g(t)$，恰有 $1/(2\tau(t))=\lambda/c(t)$。故 $\nabla^2 f=0$，由其迹和紧致无边界连通性知该势在各时刻均为空间常函数。相应微分同胚的生成向量场为零，演化仅为 $g_t=-2\lambda g_0$ 所确定的缩放。这给出模型收缩常数与熵等号关系的一致性检验，而不提供一般紧致梯度收缩孤子的分类。

</div>

## 第一百一十二章

<div data-mb-solution="ch112-ex01-answer" data-mb-for="ch112-ex01">

**练习 112.1 解。** 对任意非零 $X$，$\omega(X,JX)=g(JX,JX)=g(X,X)>0$，所以不存在非零 $X$ 与所有方向的 $\omega$ 配对为零，故非退化。取任意单位向量 $e_1$，因 $g(JX,Y)=-g(X,JY)$，有 $e_1,Je_1$ 单位且正交；二者张成的复直线的正交补对 $J$ 不变（将 $J$ 移到内积另一输入即可验证）。在补空间重复此过程得到所求标架。若 $(a_i,b_i)$ 是对应 $(e_i,Je_i)$ 的对偶一形式，则 $\omega=\sum_i a_i\wedge b_i$。由于二形式之间的楔积可交换、同一个简单二形式的平方为零，展开得
$$
 \frac{\omega^m}{m!}=a_1\wedge b_1\wedge\cdots\wedge a_m\wedge b_m.
$$
这个标架正交且顺序为复结构诱导的实定向，因此右端就是该定向下的黎曼体积形式。

</div>

<div data-mb-solution="ch112-ex02-answer" data-mb-for="ch112-ex02">

**练习 112.2 解。** 在 $\nabla J=0$ 下，使用无挠性得到
$$
 \begin{aligned}
 [JX,JY]&=J\nabla_{JX}Y-J\nabla_{JY}X,\\
 -J[JX,Y]&=-J\nabla_{JX}Y-\nabla_YX,\\
 -J[X,JY]&=\nabla_XY+J\nabla_{JY}X,\\
 -[X,Y]&=-\nabla_XY+\nabla_YX .
 \end{aligned}
$$
四式相加恰好逐项抵消，故 $N_J(X,Y)=0$。这些式子证明的是 Nijenhuis 张量消失；将其推出复坐标存在仍要用本章明确给出的 Newlander–Nirenberg 可积性定理。

</div>

<div data-mb-solution="ch112-ex03-answer" data-mb-for="ch112-ex03">

**练习 112.3 解。** 根据坐标一形式闭合，
$$
 d\omega=i\sum_{ijk}\partial_kh_{i\bar j}\,
        dz^k\wedge dz^i\wedge d\bar z^j
     +i\sum_{ij\ell}\partial_{\bar\ell}h_{i\bar j}\,
        d\bar z^\ell\wedge dz^i\wedge d\bar z^j .
$$
第一和为 $(2,1)$ 类型，固定 $k<i$ 与 $j$ 时的系数是
$i(\partial_k h_{i\bar j}-\partial_i h_{k\bar j})$。第二和为 $(1,2)$，按反全纯指标重排，其各独立系数为 $-i(\partial_{\bar\ell} h_{i\bar j}-\partial_{\bar j} h_{i\bar\ell})$（取 $\ell<j$）。两种类型张成彼此独立的子空间，故 $d\omega=0$ 当且仅当这两套差值均为零，即 (112.5)。又 $h_{i\bar j}=\overline{h_{j\bar i}}$，对第一套条件复共轭、重命名指标，恰为第二套条件。

</div>

<div data-mb-solution="ch112-ex04-answer" data-mb-for="ch112-ex04">

**练习 112.4 解。** 用 $\partial_z=(\partial_x-i\partial_y)/2$ 及其共轭，
$$
 h_{1\bar1}=g(\partial_z,\partial_{\bar z})=\frac12e^{2u}.
$$
所以 $\omega=i h_{1\bar1}dz\wedge d\bar z=e^{2u}dx\wedge dy$，其中 $dz\wedge d\bar z=-2i\,dx\wedge dy$。实二维外三形式恒零，故基本形式闭合。由 (112.6)，$\Gamma^1_{11}=h^{-1}\partial_z h=2u_z$，而 $\nabla_{\bar z}\partial_z=\nabla_z\partial_{\bar z}=0$，剩余的同类型反全纯连接是 $2u_{\bar z}$。这也核对了标准实欧氏度量对应 $h=1/2$ 的基本因子。

</div>

<div data-mb-solution="ch112-ex05-answer" data-mb-for="ch112-ex05">

**练习 112.5 解。** 对 $\widehat g=e^{2u}g$，其基本形式为 $\widehat\omega=e^{2u}\omega$。因原度量 Kähler，$d\omega=0$，而新度量 Kähler 要求 $0=d\widehat\omega=2e^{2u}du\wedge\omega$。若某点 $du\ne0$，取 $e$ 为 $du$ 的对偶单位向量，利用 $m\ge2$ 选一个单位向量 $v$ 与 $e,Je$ 都正交。由于 $\operatorname{span}(e,Je)$ 对 $J$ 不变，$Jv$ 也在其正交补，故 $du(v)=du(Jv)=0$，$\omega(v,Jv)=1$。于是
$$
 (du\wedge\omega)(e,v,Jv)=du(e)\ne0,
$$
矛盾。故 $du=0$ 处处，$u$ 在连通分支上为常数。复维一时实维为二，任何三形式都为零，不可能用这条楔积约束排除非恒定 $u$，且任意共形后的 Hermitian 度量在该可积复结构下仍为 Kähler。

</div>

## 第一百一十三章

<div data-mb-solution="ch113-ex01-answer" data-mb-for="ch113-ex01">

**练习 113.1 解。** 由第112章 $h=e^{2u}/2$，故 $\log h=2u-\log2$。又 $\partial_z=(\partial_x-i\partial_y)/2$、$\partial_{\bar z}=(\partial_x+i\partial_y)/2$，所以
$$
 P_{1\bar1}=-\partial_z\partial_{\bar z}\log h
     =-\tfrac12(u_{xx}+u_{yy}).
$$
实维二时 $P=Kg$，因此 $P_{1\bar1}=K h$。除以 $h=e^{2u}/2$ 得
$$
 K=-e^{-2u}(u_{xx}+u_{yy}).
$$
这与第二十四章相同实共形度量的曲率公式一致，也标定了复坐标中 $1/2$ 的常数。

</div>

<div data-mb-solution="ch113-ex02-answer" data-mb-for="ch113-ex02">

**练习 113.2 解。** 积复坐标中 $h=h_1\oplus h_2$ 为分块对角矩阵，故 $\log\det h=\log\det h_1+\log\det h_2$，各项分别只依赖其因子坐标。由 (113.5)，
$$
 \rho=\pi_1^*\rho_1+\pi_2^*\rho_2.
$$
同时积的基本形式 $\omega=\pi_1^*\omega_1+\pi_2^*\omega_2$。若两个因子皆为正维 Kähler–Einstein 度量，$\rho_i=\lambda_i\omega_i$，则
$\rho=\lambda_1\pi_1^*\omega_1+\lambda_2\pi_2^*\omega_2$。要求 $\rho=\lambda\omega$，在各因子的切空间上限制分别得到 $\lambda=\lambda_1$ 和 $\lambda=\lambda_2$，故当且仅当两 Einstein 常数相等时，未经额外缩放的积度量仍为 Einstein。

</div>

<div data-mb-solution="ch113-ex03-answer" data-mb-for="ch113-ex03">

**练习 113.3 解。** $h=e^{2\operatorname{Re}z}/2$ 非恒定，但
$$
 \log h=z+\bar z-\log2,\qquad
 \partial_z\partial_{\bar z}\log h=0.
$$
由 (113.4) Ricci 张量为零；在实二维这等价于 Gaussian 曲率为零。度量在给定复坐标下总是 Kähler（基本形式为二形式，其外微分为三形式，而实维数为二，故为零）。若取全纯局部坐标 $w=e^z$，则 $dw=e^z\,dz$，微分不为零，局部有全纯逆，所以
$$
 |dw|^2=e^{2\operatorname{Re}z}|dz|^2=g.
$$
于是它在每个这样的局部坐标中成为标准 Euclidean 度量。$w=e^z$ 在全平面并非一一对应，所以这里不由该坐标变换宣称全局同构。这个例子表明 Ricci 平坦仅要求 $\log\det h$ 的混合二阶导数消失，而不要求所选坐标中的行列式本身恒定。

</div>

<div data-mb-solution="ch113-ex04-answer" data-mb-for="ch113-ex04">

**练习 113.4 解。** 写 $s=|z|^2$，当 $z\ne0$ 时令列向量 $\xi=(\bar z^1,\ldots,\bar z^m)^\top$，则矩阵 $h=(1+s)^{-1}I-(1+s)^{-2}\xi\xi^*$。在 $\xi$ 方向上，秩一项 $\xi\xi^*$ 的特征值为 $s$，故 $h$ 的特征值为 $(1+s)^{-1}-s(1+s)^{-2}=(1+s)^{-2}$；在正交补上秩一项为零，特征值为 $(1+s)^{-1}$。乘积为 $(1+s)^{-(m+1)}$，在 $z=0$ 也成立。故
$$
 \rho=-i\partial\bar\partial\log\det h
      =(m+1)i\partial\bar\partial\log(1+s)
      =(m+1)\omega.
$$
度量乘 $c>0$ 时，$h'=ch,\ \log\det h'=\log\det h+m\log c$，后项空间常数，故 $\rho'=\rho$。然而 $\omega'=c\omega$，所以 $\rho'=(m+1)\omega'/c$，新 Einstein 常数为 $(m+1)/c$。

</div>

<div data-mb-solution="ch113-ex05-answer" data-mb-for="ch113-ex05">

**练习 113.5 解。** 两个度量同属给定复结构。Einstein 方程给 $\rho_i=\lambda_i\omega_i$，而 (113.6) 给 $\rho_1-\rho_2$ 是全局恰当二形式，所以 $\lambda_1[\omega_1]=\lambda_2[\omega_2]$。将形式关系与闭形式 $\omega_2^{m-1}$ 楔积，再用闭流形上的 Stokes 消去恰当项，得到
$$
 \lambda_1\int_M\omega_1\wedge\omega_2^{m-1}
     =\lambda_2\int_M\omega_2^m.
$$
两个积分严格正。具体地，在每一点选 $\omega_2$ 对应的正交复标架，把正定 Hermitian 度量 $g_1$ 相对 $g_2$ 的矩阵酉对角化，特征值 $a_1,\ldots,a_m>0$。在实相应一形式对 $(\alpha_i,\beta_i)$ 下，$\omega_2=\sum_i\alpha_i\wedge\beta_i$，$\omega_1=\sum_i a_i\alpha_i\wedge\beta_i$，故 $\omega_1\wedge\omega_2^{m-1}=(\sum_i a_i/m)\omega_2^m$ 是严格正的体积倍数。如果 $\lambda_1>0$，等式左端严格正，右端迫使 $\lambda_2>0$，排除非正值。这是固定复流形上必要的整体共形类之外的约束，并非 Kähler–Einstein 度量存在的充分判据。

</div>

## 第一百一十四章

<div data-mb-solution="ch114-ex01-answer" data-mb-for="ch114-ex01">

**练习 114.1 解。** 令 $\varphi_s=(1-s)\varphi+s\psi$。对应的系数矩阵 $h_s=(1-s)h_\varphi+s h_\psi$ 对任意非零复向量 $\xi$ 满足 $\xi^*h_s\xi=(1-s)\xi^*h_\varphi\xi+s\xi^*h_\psi\xi>0$。基本形式 $\omega_s=(1-s)\omega_\varphi+s\omega_\psi$ 闭合，故是 Kähler 形式。且 $\partial_s\omega_s=i\partial\bar\partial(\psi-\varphi)=\tfrac12d d^c(\psi-\varphi)$，于是
$$
 \frac{d}{ds}\int_M\frac{\omega_s^m}{m!}
   =\frac{1}{2(m-1)!}\int_M d\big(d^c(\psi-\varphi)\wedge\omega_s^{m-1}\big)=0 .
$$
这里使用 $\omega_s$ 闭合及 $M$ 紧无边界。故整条连线上总体积均保持；这不要求密度逐点保持。

</div>

<div data-mb-solution="ch114-ex02-answer" data-mb-for="ch114-ex02">

**练习 114.2 解。** 设 $h$ 为该 Kähler 度量的 Hermitian 矩阵。由 (112.6)，混合 Levi-Civita 连接为零，故函数 $q$ 的混合 Hessian 仅为 $\partial_i\partial_{\bar j}q$。在复双线性延拓后取实迹（两组共轭分量），得
$$
 \Delta_g q=2\sum_{ij}h^{i\bar j}\partial_i\partial_{\bar j}q=0.
$$
由散度定理 $\int_M q\Delta_g q=-\int_M|\nabla q|^2=0$，所以 $\nabla q$ 处处为零。连通性推出 $q$ 为常数。在非紧复平面中，$q(z)=\operatorname{Re}z$ 满足 $\partial_z\partial_{\bar z}q=0$，但不是常数；不能在该例上使用闭流形的无边界积分分部结论来强制梯度消失。

</div>

<div data-mb-solution="ch114-ex03-answer" data-mb-for="ch114-ex03">

**练习 114.3 解。** 由 (114.2) 和 (114.5)，
$$
 \int_M\omega_0^m=\int_M\omega_\varphi^m
                 =e^C\int_M e^{F-\lambda\varphi}\omega_0^m .
$$
各积分正且有限，故当 $\lambda=0$，
$$
 C=\log\frac{\int_M\omega_0^m}{\int_M e^F\omega_0^m}
$$
完全固定，与 $\varphi$ 无关。若 $\lambda\ne0$，设 $\widetilde\varphi=\varphi-C/\lambda$，则 $h_{\widetilde\varphi}=h_\varphi$，且 $F-\lambda\widetilde\varphi=F-\lambda\varphi+C$，所以原方程变成 $\det h_{\widetilde\varphi}=e^{F-\lambda\widetilde\varphi}\det h_0$，即新常数为零。这个规范利用了 $\lambda\ne0$，当 $\lambda=0$ 时常数变动不改变指数，不能用同样方式消去 $C$。

</div>

<div data-mb-solution="ch114-ex04-answer" data-mb-for="ch114-ex04">

**练习 114.4 解。** $C=B^{-1/2}AB^{-1/2}$ 为正定 Hermitian 矩阵，且 $C-I=B^{-1/2}(A-B)B^{-1/2}$ 半负定。所以 $C$ 的特征值 $r_i$ 都满足 $0<r_i\le1$，于是
$$
 \det A=\det B\prod_{i=1}^m r_i\le\det B.
$$
若相等，则每个 $r_i=1$，而 $C$ Hermitian 可酉对角化，故 $C=I$、$A=B$。势差 $v=\varphi-\psi$ 在局部最大值的点有实 Hessian 半负定，因而复 Hessian 也半负定：对任意实方向 $X$，其对应 $(1,0)$ 向量 $V=(X-iJX)/2$ 的复 Hessian 值为实 Hessian 在 $X,JX$ 上两个值之和除以四（在临界点二阶导数不产生坐标一阶项）。故 $h_\varphi\le h_\psi$，并由矩阵结论 $\log(\det h_\varphi/\det h_\psi)\le0$。

</div>

<div data-mb-solution="ch114-ex05-answer" data-mb-for="ch114-ex05">

**练习 114.5 解。** 写 $r^2=z\bar z$，直接微分得 $h_a=a^2/(1+a^2r^2)^2$、$h_0=1/(1+r^2)^2$。于是
$$
 \begin{aligned}
 \log(h_a/h_0)+2\varphi_a
  &=\log a^2-2\log\frac{1+a^2r^2}{1+r^2}
                        +2\log\frac{1+a^2r^2}{1+r^2}\\
  &=\log a^2.
 \end{aligned}
$$
这就是 $\lambda=2,F=0,C=\log a^2$ 的 (114.5)。当 $a\ne1$，在 $z=0$ 有 $h_a=a^2\ne1=h_0$，两度量不同。势 $\varphi_a$ 由齐次坐标表达式光滑延拓到全 $\mathbb{CP}^1$，故 (114.3) 说明总体积相等；也可由全纯自同构的拉回不改变整个流形积分直接验证。正号下不同势度量不违背前两节的非正号唯一性结论。

</div>

## 第一百一十五章

<div data-mb-solution="ch115-ex01-answer" data-mb-for="ch115-ex01">

**练习 115.1 解。** 由 Ricci 形式差公式
$\rho(t)=\rho_0-i\partial\bar\partial\log(\det h(t)/\det h_0)$，代入 $\partial_t\omega=-2\rho(t)$ 后从 $0$ 到 $t$ 积分得
$$
 \omega(t)=\omega_0-2t\rho_0+
 i\partial\bar\partial\left(2\int_0^t\log\frac{\det h(s)}{\det h_0}\,ds\right).
$$
光滑性允许把空间偏导移入时间积分；比值全局定义，故括号中确实是全局实函数。取括号为 $\varphi$，则 $\varphi(0,x)=0$，且
$$
 \partial_t\varphi(0,x)=2\log(\det h_0/\det h_0)=0 .
$$
这与度量的初导数通常非零并不矛盾，因为参考形式 $\theta(t)$ 已承担 $-2\rho_0$ 的初始变化。

</div>

<div data-mb-solution="ch115-ex02-answer" data-mb-for="ch115-ex02">

**练习 115.2 解。** 令 $v=\varphi-\psi$、$H_s=(1-s)h_\psi+s h_\varphi$，它们在每个时空点上正定。对对数行列式沿连线积分，得到
$$
 \partial_t v=2\left(\log\det h_\varphi-\log\det h_\psi\right)
              =\sum_{ij}A^{i\bar j}\partial_i\partial_{\bar j}v,\qquad
 A^{i\bar j}=2\int_0^1 H_s^{i\bar j}\,ds.
$$
参考矩阵与 $\log\det h_0$ 完全抵消。逆 Hermitian 矩阵（按第112章的逆指标约定）构成的主部为正，连续积分仍为正；在每个共同存在的紧时间段，由正定光滑性可取统一正余量。故这是线性严格抛物方程，无零阶项。闭流形上其最大值随时间不增、最小值不减；可直接用 $v-\varepsilon t$ 的首次正最大排除论证及对 $-v$ 同样论证，再令 $\varepsilon\downarrow0$。由于 $v(0)=0$，得 $v\equiv0$。这证明的是 (115.7) 所选规范的势唯一性，与一般普通 Ricci 流的张量唯一性应区分。

</div>

<div data-mb-solution="ch115-ex03-answer" data-mb-for="ch115-ex03">

**练习 115.3 解。** 记 $c(t)=1-2\lambda t>0$。此时 $\theta(t)=c(t)\omega_0$。试取空间常值 $\varphi(t)$，从而 $i\partial\bar\partial\varphi=0$、$H=c(t)h_0$，行列式比为 $c(t)^m$。势方程简化为 $\varphi'(t)=2m\log c(t)$，初值为零。若 $\lambda=0$，$c(t)=1$，唯一的空间常值解为零；若 $\lambda\ne0$，
$$
 \varphi(t)=-\frac m\lambda\big(c(t)\log c(t)-c(t)+1\big).
$$
其初始值为零，求导正好得 $2m\log c(t)$。这给定了势的时间规范，虽然空间 Hessian 一直为零，度量仍通过参考形式改变。只要 $c(t)>0$，矩阵正定，得到 $\omega(t)=c(t)\omega_0$；到 $c=0$ 时正定性失去，不能把公式继续当作 Ricci 流度量。

</div>

<div data-mb-solution="ch115-ex04-answer" data-mb-for="ch115-ex04">

**练习 115.4 解。** 令 $c_i(t)=1-2\lambda_i t$。在 $c_i>0$ 时，积形式 $\omega(t)=c_1\pi_1^*\omega_1+c_2\pi_2^*\omega_2$ 正定、闭合。由积 Ricci 形式公式及常数缩放不改变 Ricci 形式，
$$
 \rho(t)=\lambda_1\pi_1^*\omega_1+\lambda_2\pi_2^*\omega_2.
$$
因此 $\partial_t\omega=-2\rho(t)$。现在若某个时刻 $t$ 的移动类有正定代表 $\widehat\omega$，将其限制到复子流形 $M_1\times\{p\}$，所得仍为 Kähler 形式，且其类为 $c_1(t)[\omega_1]$。设第一因子复维数为 $m_1\ge1$。与 $\omega_1^{m_1-1}$ 楔积后积分，Stokes 给
$$
 0<\int_{M_1}\widehat\omega|_{M_1}\wedge\omega_1^{m_1-1}
                  =c_1(t)\int_{M_1}\omega_1^{m_1}.
$$
正性由两个正定形式的相对酉对角化而来，所以 $c_1(t)>0$ 必不可少。对 $t\ge1/(2\lambda_1)$，右端非正，矛盾。使用这条一阶楔积比较而非单独取 $m_1$ 次幂，避免了负倍数在偶数维时的符号误判。

</div>

<div data-mb-solution="ch115-ex05-answer" data-mb-for="ch115-ex05">

**练习 115.5 解。** 固定复结构时，$\partial_t h_{i\bar j}=-2P_{i\bar j}$（$P=\operatorname{Ric}$）。Jacobi 行列式求导给
$$
 \partial_t\log\frac{\det h(t)}{\det h_0}
          =-2\sum_{ij}h^{i\bar j}P_{i\bar j}=-R(t).
$$
最后一步因为 Ricci 仅混合类型，而实迹计算包含全纯、反全纯两组对角贡献。又由 (114.2) 及 $\omega^m/m!=dV_g$，有 $\partial_t dV_g=-R\,dV_g$，从而
$$
 \frac{d}{dt}\operatorname{Vol}_{g(t)}(M)=-\int_M R(t)\,dV_{g(t)}.
$$
在 Einstein 缩放模型 $g(t)=cg_0$ 中，$R(t)=2m\lambda/c$、体积为 $c^m\operatorname{Vol}_{g_0}(M)$。其直接时间导数 $mc^{m-1}(-2\lambda)\operatorname{Vol}_{g_0}(M)$ 与 $-(2m\lambda/c)c^m\operatorname{Vol}_{g_0}(M)$ 一致，核对了实维数 $2m$ 和流的因子二。

</div>
