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
其速度向量为 $(-1,0)$，速率为 $1$。对 $1\le a\le b$，有 $L_\gamma[a,b]=1/a-1/b\le1$；取 $a=1$、$b\to+\infty$，这些长度趋于 $1$。所以全长为 $1$，但没有原参数值对应新读数 $1$。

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

反过来，若 $T_\gamma(t)$ 恒等于某个单位向量 $e_0$，则 $\gamma'(t)=v_\gamma(t)e_0$。积分得到 $D=e_0 L_\gamma[a,b]$，取范数即得等号。此时曲线沿着一条线段始终朝同一方向行进。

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

但 $a$ 与 $c$ 在整个实轴上的反向变换是 $s\mapsto\sqrt[3]{s}$。它在 $0$ 处的右差商为 $s^{-2/3}$（$s>0$），不是趋于有限的数，所以在 $0$ 不可微。$a,c$ 不相容。中间图 $b$ 只覆盖了它们交叠的一部分，不能用来判断零点处的相容性。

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

$y\circ x^{-1}$ 是光滑的立方函数，但 $x\circ y^{-1}$ 是立方根函数，在 $0$ 处的差商为 $\sqrt[3]{z}/z=|z|^{-2/3}$（$z\ne0$），没有有限极限。因此逆转移不可微，两图不能同属一套光滑图册。这个例子也解释了为什么只检查一个方向不够：立方函数在 $0$ 处的导数为零，把原本不同的速度都送成了零。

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
这个零值只说明楔积在这一对向量上的读数为零。例如它在前两个坐标基向量上取 $1$。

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
后两个楔积各经两次交换可排成 $dx\wedge dy\wedge dz$。由定义 5.4，它们都与第一项中的楔积同号，故 $d\eta_c=(2+c)\,dx\wedge dy\wedge dz$。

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

从上述公式和原点处的值可读出 $F_x(0,y)=0$、$F_y(x,0)=x$，于是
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

**练习 6.3 解。** 先走竖边、再走横边所得的表达式是
$$
g(x,y)=\int_{y_0}^y Q(x_0,t)\,dt+\int_{x_0}^x P(s,y)\,ds.
$$
由定义 6.1 和命题 6.2，$f(x,y)-g(x,y)$ 等于沿以下闭路的一形式积分：
$$
(x_0,y_0)\longrightarrow(x,y_0)\longrightarrow(x,y)
\longrightarrow(x_0,y)\longrightarrow(x_0,y_0).
$$
若 $x\ne x_0$ 且 $y\ne y_0$，闭路围成的闭矩形包含在 $U$ 中。第一条边若向右，只有当 $y>y_0$ 时内部才在左侧；第一条边若向左，只有当 $y<y_0$ 时内部才在左侧。所以 $(x-x_0)(y-y_0)>0$ 时闭路为正向，小于零时为反向。无论哪种方向，定理 6.5 和 $Q_x-P_y=0$ 都给出积分为零；反向时再用命题 6.2。若 $x=x_0$ 或 $y=y_0$，两种走法都有一段常值段，余下的线段相同，积分仍相等。因此 $f=g$。

固定 $x$，在 $f$ 的原表达式中对积分上限 $y$ 用一元微积分基本定理，得 $f_y=Q(x,y)$。固定 $y$，对 $g$ 的表达式用同样的办法，得 $f_x=P(x,y)$。两个偏导都连续，故由多元微积分的连续偏导判据，$f$ 为 $C^1$，且 $df=P\,dx+Q\,dy$。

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

剩下两组边。最外侧的边按区间积分的可加性拼成 $\Gamma_{\mathrm{out}}$，其方向是逆时针。孔的上边向右，下边向左，左边向上，右边向下，围成的是顺时针边界。因此孔边的贡献为 $-\oint_{\Gamma_{\mathrm{in}}}\omega$。把这两组边的积分相加，就得到所求公式。整个计算只在四个闭矩形上使用系数，没有用到孔内的值。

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

第二条曲线在 $[0,1/2]$ 从 $0$ 走到 $1$，在 $[1/2,1]$ 又从 $1$ 走回 $0$。它的长度为
$$
\int_0^{1/2}(4-8s)\,ds+\int_{1/2}^1(8s-4)\,ds=1+1=2.
$$
$\psi$ 虽然光滑且满射，却不是严格单调的。仅仅覆盖同一个参数区间，不能排除往返重走。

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
沿 $x$ 轴趋向原点时，该值始终为 $1$；沿 $y$ 轴趋向原点时，该值始终为 $4$。若存在连续延拓，那么用原点附近有效的直角坐标取其矩阵元 $b(\partial_x,\partial_x)$，应当得到一个在原点连续的函数。这两个不同的极限使之不可能。因此这里不仅不能延拓为黎曼度量，甚至不能延拓为连续的双线性形式族。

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
这就说明了对点值的依赖关系。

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

若 $E,H$ 是同一组光滑坐标的坐标向量场，它们作用在任意光滑函数上的两次偏导就可以交换，其括号应为零。这里 $[E,H](\theta)=-r^{-2}$ 处处非零，故它们不是坐标场。式（8.3）的推导使用了坐标场的括号为零这一条件，不能只凭这组基的内积为常数就代入该式。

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
