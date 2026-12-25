# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 初始温差 $T_2(0)-T_1(0)=40\,\mathrm{K}$。由命题 1.3，$T_2(t)-T_1(t)$ 也按因子 $e^{-\lambda t}$ 衰减，因此
$$
e^{-\lambda(2\,\mathrm{s})}=\frac{10}{40}=\frac14,\qquad
\lambda=(\log 2)\,\mathrm{s}^{-1}.
$$
用命题 1.3 中 $\lambda$ 与 $k$ 的关系，得到
$$
k=\frac{\lambda}{C_1^{-1}+C_2^{-1}}
=\frac34\log 2\,\mathrm{W/K}.
$$

由命题 1.2 的守恒式，$T_*=(3\cdot 290+330)\,\mathrm{K}/4=300\,\mathrm{K}$。在 $2\,\mathrm{s}$ 时，式 (1.2) 的权重 $r$ 等于 $1/4$，所以
$$
T_1(2\,\mathrm{s})=\left(300-\frac{10}{4}\right)\mathrm{K}=297.5\,\mathrm{K},
\qquad
T_2(2\,\mathrm{s})=\left(300+\frac{30}{4}\right)\mathrm{K}=307.5\,\mathrm{K}.
$$
初始通量 $J(0)=k(-40\,\mathrm{K})<0$。按照定义 1.1 的正方向，能量最初从库 $2$ 流向库 $1$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 两库热容相等，且 $k>0$，由命题 1.3，终温是初温的算术平均 $T_*=3T_0/2$。用定义 1.4 分别以极限温度的熵减去初温的熵，得到
$$
\Delta S_1=C\log\frac{3T_0/2}{2T_0}=C\log\frac34<0,\qquad
\Delta S_2=C\log\frac{3T_0/2}{T_0}=C\log\frac32>0.
$$
因此
$$
\Delta S_{\mathrm{tot}}=C\log\frac98>0.
$$
改用 $\alpha T_{\mathrm{ref}}$ 后，每个库在每个温度上的熵值都比原来少 $C\log\alpha$。计算同一库的终态减初态时，这个常数相消，所以两个分库熵变与总熵变都不变。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 令 $x=T_1$，则约束给出 $T_2=y(x)=(B-C_1x)/C_2$。正温要求 $0<x<B/C_1$。在这个开区间上，定义 1.4 的总熵是
$$
F(x)=C_1\log\frac{x}{T_{\mathrm{ref}}}
     +C_2\log\frac{y(x)}{T_{\mathrm{ref}}}.
$$
由于 $y'(x)=-C_1/C_2$，
$$
F'(x)=C_1\left(\frac1x-\frac1{y(x)}\right)
     =\frac{C_1(y(x)-x)}{x\,y(x)}.
$$
分母为正，$y(x)-x=(B-(C_1+C_2)x)/C_2$。因此 $F'$ 在 $x_* = B/(C_1+C_2)$ 左边为正，在右边为负。因为 $0<x_*<B/C_1$，对任意不同于 $x_*$ 的可行 $x$，在连接 $x$ 与 $x_*$ 的闭区间上应用中值定理，就得到 $F(x)<F(x_*)$。

所以唯一最大点是 $T_1=T_2=B/(C_1+C_2)$，最大值为
$$
(C_1+C_2)\log\frac{B}{(C_1+C_2)T_{\mathrm{ref}}}.
$$
若 $B=C_1a_1+C_2a_2$，这个最大点就在命题 1.2 给出的守恒约束上。极值计算找到了该约束下熵最高的状态，并没有假定实际演化一定能到达它。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 由命题 1.3 的温差公式和命题 1.5 的熵率公式，
$$
\dot S_{\mathrm{tot}}(u)
=\frac{k\Delta_0^2}{T_1(u)T_2(u)}e^{-2\lambda u}.
$$
命题 1.3 保证 $m^2\le T_1(u)T_2(u)\le M^2$，且 $m>0$。所以
$$
\frac{k\Delta_0^2}{M^2}e^{-2\lambda u}
\le \dot S_{\mathrm{tot}}(u)
\le \frac{k\Delta_0^2}{m^2}e^{-2\lambda u}.
$$
在有限区间 $[t,b]$ 上，熵率连续，由微积分基本定理，其中间一项的积分为 $S_{\mathrm{tot}}(b)-S_{\mathrm{tot}}(t)$。令 $b\to\infty$，用命题 1.5 的极限和 $\lambda>0$，得到
$$
\frac{k\Delta_0^2}{2\lambda M^2}e^{-2\lambda t}
\le S_*-S_{\mathrm{tot}}(t)
\le \frac{k\Delta_0^2}{2\lambda m^2}e^{-2\lambda t}.
$$

要得到准确的极限，取任意 $0<\varepsilon<T_*$。由命题 1.3 的收敛结论，当 $t$ 足够大时，对所有 $u\ge t$，两温度都在 $[T_*-\varepsilon,T_*+\varepsilon]$ 内。用这两个端点替换积分估计中的 $m,M$，并令 $A=k\Delta_0^2/(2\lambda)$，便有
$$
\frac{A}{(T_*+\varepsilon)^2}
\le e^{2\lambda t}\bigl(S_*-S_{\mathrm{tot}}(t)\bigr)
\le \frac{A}{(T_*-\varepsilon)^2}.
$$
当 $\varepsilon\downarrow 0$，两个界趋于同一个值，故所求极限为
$$
\frac{k\Delta_0^2}{2\lambda T_*^2}.
$$

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 这里 $k<0$，不能直接套用命题 1.3 的正性结论。不过，式 (1.1) 相加仍给出 $T_1+T_2=700\,\mathrm{K}$，因为这一步只用到两个通量相消。令 $\Delta=T_1-T_2$，两式相减给出 $\dot\Delta=(2\,\mathrm{s}^{-1})\Delta$。用命题 1.3 证明中的乘积法，把 $e^{-2t/(1\,\mathrm{s})}$ 乘到 $\Delta$ 上，所得乘积的导数为零。由初值 $\Delta(0)=100\,\mathrm{K}$，解得
$$
T_1(t)=\left(350+50e^{2t/(1\,\mathrm{s})}\right)\mathrm{K},\qquad
T_2(t)=\left(350-50e^{2t/(1\,\mathrm{s})}\right)\mathrm{K}.
$$
这两式满足初值，求导后也满足原方程。第一库一直为正；第二库严格降温，在 $e^{2t/(1\,\mathrm{s})}=7$ 时首次到达零。因此两温度保持为正的区间是 $0\le t<(\log 7)\,\mathrm{s}/2$。

在这个区间内，定义 1.4 的对数仍有定义。对它求导，再用式 (1.1)，得到
$$
\dot S_{\mathrm{tot}}
=-\frac{J}{T_1}+\frac{J}{T_2}
=k\frac{(T_1-T_2)^2}{T_1T_2}<0.
$$
最后的符号来自 $k<0$、温差不为零且两温度为正。由中值定理，总熵在该区间严格下降。负系数让能量从较冷的库流向较热的库；能量依旧守恒，却不再保证温度始终为正，也不再给出增熵。到第二库温度为零时，定义 1.4 的熵公式已不能使用。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。**　右库无其他能量交换，由命题 2.1 的能量账，$J=\dot E_R=-7\,\mathrm W$。由定义 2.1，
$$
X=\left(\frac1{320}-\frac1{280}\right)\mathrm{K}^{-1}
=-\frac{1}{2240}\,\mathrm{K}^{-1}.
$$
故 $\sigma=JX=(1/320)\,\mathrm{W/K}>0$。热流从较热的右库流向较冷的左库。若实际传热反向而温度不变，则 $J=+7\,\mathrm W$，$X$ 仍为负，所得 $\sigma=-(1/320)\,\mathrm{W/K}$。这不满足孤立系统的熵不减条件。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。**　按命题 2.1，$X\ge 0$ 时 $\sigma=aX^2$，$X<0$ 时 $\sigma=bX^2$，所以熵产率总是非负。由定义 2.1，在固定平均温度下，
$$
\frac{X}{\delta}=\frac{1}{T_0^2-\delta^2/4}\longrightarrow\frac1{T_0^2}
\qquad(\delta\to 0,\ \delta\ne 0).
$$
因为 $X$ 与 $\delta$ 同号，$J/\delta$ 的右极限为 $a/T_0^2$，左极限为 $b/T_0^2$。若存在同一个 $G$ 使所给近似成立，两侧极限都必须等于 $G$，这与 $a\ne b$ 矛盾。该响应在零处连续，却不满足命题 2.2 的可微条件；熵产非负不能代替这个条件。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。**　将给定的线性关系代入命题 2.1 的准确式，得到
$$
\sigma=\frac{G\delta^2}{T_0^2-\delta^2/4},\qquad
\sigma_{\mathrm{app}}=\frac{G\delta^2}{T_0^2}.
$$
对非零温差，两端温度为正，故 $0<T_0^2-\delta^2/4<T_0^2$，近似值偏小。相对误差为
$$
\frac{|\sigma_{\mathrm{app}}-\sigma|}{\sigma}
=1-\frac{T_0^2-\delta^2/4}{T_0^2}
=\frac{\delta^2}{4T_0^2}.
$$
所以误差不超过 $10^{-4}$ 当且仅当 $0<|\delta|\le 2T_0\sqrt{10^{-4}}=6\,\mathrm K$。在 $\delta=0$ 时两值均为零，按题意定义的相对误差没有分母。这个界只控制把 $T_LT_R$ 换成 $T_0^2$ 的误差；计算已假定热流服从线性关系，因而不能拿这个界去验证该假设。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。**　命题 2.3 保证两段稳态热流相等。要使 $J=12\,\mathrm W$，第一段温降须为 $J/G_1=4\,\mathrm K$，所以 $T_M=299\,\mathrm K$。第二段温降为 $2\,\mathrm K$，故 $G_2=J/(T_M-T_B)=6\,\mathrm{W/K}$。

一般地，若 $G_2$ 有限且为正，两段热导都为正，又有 $T_A>T_B$。由命题 2.3 的加权平均公式，$T_M$ 严格介于两端之间。因此
$$
0<J=G_1(T_A-T_M)<G_1(T_A-T_B)=18\,\mathrm W.
$$
反过来，对任意满足这一不等式的 $J$，取 $T_M=T_A-J/G_1$，则 $T_B<T_M<T_A$。选 $G_2=J/(T_M-T_B)$ 就得到一个有限正值，而且两段接触律都给出指定的 $J$。所以全部可达热流构成开区间 $(0,18\,\mathrm W)$。下端只在 $G_2$ 趋于零时逼近，上端只在 $G_2$ 趋于无穷大时逼近。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。**　节点的能量收支仍是 $\dot E_M=J_1-J_2$；命题 2.3 只在求稳态时才把右侧置零。代入 $dE_M/dT_M=C$ 和两段接触律，有
$$
C\dot T_M
=G_1(T_A-T_M)-G_2(T_M-T_B)
=-(G_1+G_2)(T_M-T_*),
\qquad
T_*=\frac{G_1T_A+G_2T_B}{G_1+G_2}.
$$
令 $k=(G_1+G_2)/C>0$。上式给出 $e^{kt}(T_M-T_*)$ 的时间导数为零，其初值为 $T_i-T_*$。因此
$$
T_M(t)=T_*+(T_i-T_*)e^{-kt}.
$$
这是 $T_i$ 和 $T_*$ 的加权平均，始终留在两端温度之间。又因 $J_1-J_2=-(G_1+G_2)(T_M-T_*)$，若 $T_i=T_*$，两段热流始终相等；若 $T_i\ne T_*$，指数项在有限时刻不为零，两段只在 $t\to\infty$ 的极限中达到相等。

命题 2.4 证明中的单段熵产式只要求该接触不积累熵，并不要求节点已稳态。因此任一时刻
$$
\begin{aligned}
\sigma_1+\sigma_2
&=J_1\left(\frac1{T_M}-\frac1{T_A}\right)
 +J_2\left(\frac1{T_B}-\frac1{T_M}\right)\\
&=\frac{J_2}{T_B}-\frac{J_1}{T_A}
  +\frac{J_1-J_2}{T_M}.
\end{aligned}
$$
每一段仍分别给出非负熵产。最后一项没有消去，是因为两段在节点处的熵流不同：节点净收到的热功率为 $J_1-J_2$。按第 1.3 节的平衡熵关系，这一项正是节点自身的熵变化率 $\dot E_M/T_M$。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 由（3.1），三个节点起初流入的净热量每秒分别为 $10+40=50$、$-10+10=0$、$-40-10=-50$，单位为 $\mathrm W$。各除以本节点的热容，得到
$$
(\dot T_1(0),\dot T_2(0),\dot T_3(0))=(50,0,-50/3)\,\mathrm{K/s}.
$$
由命题 3.3，初始产熵率为
$$
\dot S(0)=\left(
\frac{100}{290\cdot300}
+\frac{100}{300\cdot310}
+\frac{800}{290\cdot310}
\right)\mathrm{W/K}
=\frac{1000}{290\cdot310}\,\mathrm{W/K}>0.
$$
节点 $2$ 的净热流为零，不意味着连到它的边没有热流或不产生熵。图连通且初温为正，由定理 3.4，最终共同温度为
$$
\bar T=\frac{290+2\cdot300+3\cdot310}{1+2+3}\,\mathrm K
=\frac{910}{3}\,\mathrm K.
$$

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 令 $d=x_1-x_2$。由约束 $C_1x_1+C_2x_2=0$，
$$
x_1=\frac{C_2d}{C_1+C_2},\qquad x_2=-\frac{C_1d}{C_1+C_2}.
$$
所以 $C_1x_1^2+C_2x_2^2=C_1C_2d^2/(C_1+C_2)$，而 $\mathcal D(x)=gd^2$。在归一化条件下 $d\ne 0$，故定理 3.4 取最小值时的每个可行向量都给出
$$
\lambda=\frac{g(C_1+C_2)}{C_1C_2}
=g\left(\frac1{C_1}+\frac1{C_2}\right).
$$
这恰好是第 3.3 节的双热库温差衰减率。两个热容乘以 $r$ 后，$\lambda$ 变为原来的 $1/r$。第 3.2 节的 $L=gT_0^2$ 不含热容，因而不变。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 由（3.1），$\dot T_1(0)=2(301-300)\,\mathrm{K/s}=2\,\mathrm{K/s}$。导数连续，因此节点 $1$ 在初始时刻之后的一段时间内升温。图连通，各初温为正，由定理 3.4，
$$
\lim_{t\to\infty}T_1(t)=\bar T=\frac{300+301+290}{3}\,\mathrm K=297\,\mathrm K.
$$
取一个温度已经升到 $300\,\mathrm K$ 以上的早期时刻，再取一个它已低于 $300\,\mathrm K$ 的较晚时刻。由中值定理，两者之间至少有一点的导数为负；由导数连续，该点附近有一段降温时间。温度虽然改变了变化方向，却不能超出初始温区：命题 3.2 给出 $290\,\mathrm K\le T_1(t)\le 301\,\mathrm K$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 在 $A$ 上取 $x_i=1/C_A$，在 $B$ 上取 $x_i=-1/C_B$。其热容加权和为 $1-1=0$。记 $q=1/C_A+1/C_B$，则 $\sum_i C_i x_i^2=q$。组内各边的两端分量相等，只有跨组边对 $\mathcal D(x)$ 有贡献，所以 $\mathcal D(x)=\varepsilon q^2$。将 $x$ 除以 $\sqrt q$ 后代入定理 3.4 的最小值，得到 $\lambda\le\varepsilon q$。因此，即使每个 $\varepsilon>0$ 都使图连通，也没有一个与 $\varepsilon$ 无关的正的 $\lambda$ 下界。

记跨组边的端点为 $a\in A$、$b\in B$，设 $U_A(t)=\sum_{i\in A}C_iT_i(t)$。按命题 3.2 的配对方法对 $A$ 内的节点求和，组内边相消，留下
$$
\dot U_A=\varepsilon(T_b-T_a)\le\varepsilon(M-m),
$$
其中不等式用的是命题 3.2 的温区结论。积分得到
$$
\frac{U_A(t)}{C_A}-m\le\frac{\varepsilon(M-m)t}{C_A}.
$$
由（3.2），$\bar T-m=C_B(M-m)/(C_A+C_B)$。因此，要使 $U_A(t)/C_A$ 到达 $(m+\bar T)/2$，必须有
$$
t\ge\frac{C_A C_B}{2\varepsilon(C_A+C_B)}.
$$
合并后的图连通，由定理 3.4，组内均温趋于 $\bar T$。它从 $m$ 连续变化到高于所要求的中间值，所以首次达到该值的时刻存在，并满足这个下界。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 令 $\Delta=T_1-T_2$，$\Delta_0=\Delta(0)>0$。能量平衡给出 $C\dot T_1=-a\Delta^3$、$C\dot T_2=a\Delta^3$，所以温度的平均值 $\bar T=(T_1(0)+T_2(0))/2$ 恒定，且
$$
\dot\Delta=-\frac{2a}{C}\Delta^3.
$$
在 $\Delta>0$ 的区间内，$(\Delta^{-2})'=4a/C$，故
$$
\Delta(t)=\left(\Delta_0^{-2}+\frac{4a}{C}t\right)^{-1/2}.
$$
右侧在任意有限的 $t\ge 0$ 都为正，不会在有限时刻失去求解时的正性条件。代回 $T_1=\bar T+\Delta/2$、$T_2=\bar T-\Delta/2$ 即得到全时解。由于 $0<\Delta(t)\le\Delta_0$，两座热库始终留在正的初始温区内。

用第 3.2 节的热库熵账，不需要假定线性热流，便有
$$
\dot S=-\frac{a\Delta^3}{T_1}+\frac{a\Delta^3}{T_2}
=\frac{a\Delta^4}{T_1T_2}\ge 0.
$$
但显式解给出 $\sqrt t\,\Delta(t)\to\sqrt{C/(4a)}>0$。若 $\Delta(t)\le Ke^{-\mu t}$ 对所有 $t\ge 0$ 成立，则 $\sqrt t\,\Delta(t)\le K\sqrt t\,e^{-\mu t}\to0$，矛盾。可见产熵非负并不单独保证指数逼近。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 每个内点都能沿路径到达定温边界，故命题 4.2 适用。三个稳态方程为
$$
2u_1-u_2=0,\qquad -u_1+2u_2-u_3=2,\qquad -u_2+2u_3=1.
$$
由第一式和第三式，$u_1=u_2/2$，$u_3=(u_2+1)/2$。代入第二式，得到 $u_2-1/2=2$，故
$$
(u_1,u_2,u_3)=\left(\frac54,\frac52,\frac74\right).
$$
两条接边界的边热导都是 $1$，冷端温升为零，所以左端收到 $5/4$ 瓦，右端收到 $7/4$ 瓦。两者之和为 $3$ 瓦，与式（4.2）的总供热功率相符。

取式（4.3）中的 $v=w=u$，并用稳态方程，得 $D(u)=\sum_{i\in I}p_i u_i=2(5/2)+7/4=27/4$。由命题 4.2，最小值在 $u$ 处取得，等于 $\tfrac12D(u)-\sum_{i\in I}p_i u_i=-27/8$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 记两次稳态温升之差为 $w$。边界固定，故 $w_b=0$。两次稳态方程相减，得到
$$
2w_1-w_2=1,\qquad w_2-w_1=0,\qquad w_3=0.
$$
第二式给 $w_2=w_1$，代入第一式便得 $(w_1,w_2,w_3)=(1,1,0)$。虽然全图连通，从 $3$ 到增源点 $1$ 的路却必须经过定温点 $b$，所以按命题 4.5，$3$ 不会严格升温。

若原来各处均无热源，由命题 4.2，原稳态全为零。改后节点 $2$ 仍无源，却与节点 $1$ 并列最热。它只通过一条边与 $1$ 相连，又没有自己的热源，因此稳态时那条边的热流必须为零，两端就必须同温。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 两个稳态都满足零边界条件，并由命题 4.2 唯一确定。由于 $(Lu^{(c)})_i$ 只在 $i=c$ 时取 $1$，其余内点取零，式（4.3）给出
$$
\begin{aligned}
u_c^{(a)}
&=\sum_{i\in I}u_i^{(a)}(Lu^{(c)})_i\\
&=\sum_{\{i,j\}\in E}g_{ij}
  (u_i^{(c)}-u_j^{(c)})(u_i^{(a)}-u_j^{(a)})\\
&=\sum_{i\in I}u_i^{(c)}(Lu^{(a)})_i
=u_a^{(c)}.
\end{aligned}
$$
第三个等号用的是式（4.3）中交换两个节点表后的等式。若 $a,c$ 之间没有只经过内点的路径，就把只在 $a$ 发热的情形与全零热源比较。由命题 4.5，$c$ 点的温升增量为零；全零热源的稳态也为零，故 $u_c^{(a)}=0$。已证的等式随即给出 $u_a^{(c)}=0$。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 由式（4.1），
$$
\dot u_1=2-2u_1+u_2,\qquad \dot u_2=u_1-2u_2.
$$
令 $m=(u_1+u_2)/2$，$d=(u_1-u_2)/2$。两式相加与相减，分别得到
$$
\dot m=1-m,\qquad \dot d=1-3d,\qquad m(0)=1,\quad d(0)=-1.
$$
因为 $e^t(m-1)$ 和 $e^{3t}(d-1/3)$ 的导数都为零，代入初值得 $m=1$、$d=1/3-(4/3)e^{-3t}$。还原为
$$
u_1(t)=\frac43-\frac43e^{-3t},\qquad
u_2(t)=\frac23+\frac43e^{-3t}.
$$
两内点的平均温升始终为 $1$，因此边界点不会是热点。$d$ 从负值严格增加，且仅在 $t=(\log 4)/3$ 时为零。在此之前节点 $2$ 最热，在此之后节点 $1$ 最热，该时刻两点并列。长期温升分别为 $4/3$ 和 $2/3$，也满足把两内点时间导数置零所得的稳态方程。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 每条边的两笔有号热功率相消，所以加总节点方程得 $C_K\bar u'(t)=\sum_{i\in K}p_i$，即 $\bar u(t)=\bar u(0)+st$。令 $v(t)=u(t)-\bar u(t)\mathbf 1$。因为 $L\mathbf 1=0$，它满足
$$
C_i\dot v_i=(p_i-sC_i)-(Lv)_i,\qquad
\sum_{i\in K}C_i v_i=0.
$$
新的源 $p_i-sC_i$ 的总和为零。为求它的稳态，任取 $c\in K$ 暂作零温升边界，由命题 4.2 解其余节点的方程；连通性保证接地。各行散热量之和为零，而新源的总和也为零，故 $c$ 处被略过的方程自动满足。再减去所得解的热容加权平均值，即得
$$
(Lv^*)_i=p_i-sC_i\quad(i\in K),\qquad \sum_{i\in K}C_i v_i^*=0 .
$$
若有两个这样的解，它们的差满足 $Lw=0$。将差乘回方程并按边配对，得 $D(w)=0$；连通性说明差为常数，零加权平均又使该常数为零。这证明了 $v^*$ 的唯一性。

差 $w(t)=v(t)-v^*$ 按无源的闭网络方程演化，热容加权平均为零。若 $|K|\ge2$，给 $w$ 加一个足够大的常数，使初始各分量为正；此改动不改变方程。对加常数后的解应用第 3 章定理 3.4，它指数收敛到由热容加权平均确定的那个常数。减回常数即得 $w(t)\to0$。若 $|K|=1$，$v(t)=v^*=0$ 恒成立。

因此总功率非零时，虽然相对平均值的温差有固定极限，平均值却线性漂移，不可能有稳态。总功率为零时，$s=0$，$v^*$ 加上任意共同常数都给出稳态；从给定初值演化时，常数取原先的平均值 $\bar u(0)$。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1　题解。** 两条边上的详细平衡分别要求 $\pi_2=2\pi_1$、$\pi_3=3\pi_2$。用 $\sum_i\pi_i=1$ 归一化，得到 $\pi=(1,2,6)/9$。在当前均匀状态，$J_{12}=(2-1)/3=1/3$、$J_{23}=(3-1)/3=2/3$。每条边的点概率比为 $1$，所以
$$
\dot S=0,\qquad
\Phi=\frac13\log2+\frac23\log3,\qquad
\sigma=\frac13\log2+\frac23\log3>0.
$$
最后一个等式可用命题 5.4，也可直接注意两个方向的流量比此时就是率比。均匀状态下系统熵的一阶变化为零，但分布不是稳态，边上的概率收支没有平衡。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2　题解。** 令 $\beta=1/(k_{\mathrm B}T)$、$Z=\sum_i e^{-\beta E_i}$，并令 $\pi_i=e^{-\beta E_i}/Z$。正反率比 $e^{-\beta(E_j-E_i)}$ 恰等于 $\pi_j/\pi_i$，所以每条边都满足 $\pi_i k_{ij}=\pi_j k_{ji}$。把主方程代入能量均值的导数，每条固定取向的边贡献 $J_{ij}(E_j-E_i)$，故
$$
\Phi=\sum_{(i,j)\in\mathcal E}J_{ij}\log\frac{k_{ij}}{k_{ji}}
=-\beta\sum_{(i,j)\in\mathcal E}J_{ij}(E_j-E_i)=-\beta\dot{\bar E}.
$$
再由 $\log\pi_i=-\beta E_i-\log Z$，
$$
\bar E-k_{\mathrm B}T S(p)=k_{\mathrm B}T\big(D(p\Vert\pi)-\log Z\big).
$$
温度和能级都固定，$\log Z$ 为常数。正分量时，定理 5.6 给出自由能导数 $-k_{\mathrm B}T\sigma\le0$。若初始有零分量，质量为零的连通分量始终不贡献能量和熵。对其他分量，记其守恒的总质量为 $m_C>0$，并以 $p_i/m_C$ 作为分量内概率。命题 5.2 使它在 $t>0$ 的各项为正，详细平衡用分量内归一化的 Gibbs 分布仍成立，所以各分量内自由能不增。整个系统 自由能等于这些分量内自由能以 $m_C$ 加权之和，再加常数 $k_{\mathrm B}T\sum_C m_C\log m_C$，因此同样不增。由熵的连续性，结论延伸至初始时刻。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3　题解。** 对称转移率给出每个 $\log(k_{ij}/k_{ji})=0$，所以 $\Phi=0$，命题 5.4 变成 $\dot S=\sigma$。在正状态下，等号恰在各条边的两方向流量一致时成立，即相邻 $p_i=p_j$。若图连通，这迫使 $p_i=1/n$。图不连通时，只能推出每个分量内的分布相平。令四状态仅有两条边 $1\leftrightarrow2$、$3\leftrightarrow4$，正反率皆为 $1$；取 $p=(3/8,3/8,1/8,1/8)$。每条边净流为零，故这个分布始终保持、$\dot S=0$，但全图分布不均匀。若初始有零分量，连通模型的等号判据在任意 $t>0$ 仍适用，因为此时所有分量为正。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4　题解。** 例题给出 $p(t)\to\pi=(2/3,1/3)$。由定理 5.6，
$$
\int_0^\infty \sigma(p(t))\,\mathrm dt
=D(p(0)\Vert\pi)-D(\pi\Vert\pi)
=\tfrac12\log(3/4)+\tfrac12\log(3/2)
=\tfrac12\log(9/8).
$$
对固定边 $1\to2$，由例中的净流得 $\Phi(p(t))=\tfrac12e^{-3t}\log2$，所以积分为 $(\log2)/6$。另一方面，系统熵差为
$$
S(\pi)-S(p(0))=\log3-\frac23\log2-\log2
=\log3-\frac53\log2.
$$
把它与 $(\log2)/6$ 相加，得 $\log3-\tfrac32\log2=\tfrac12\log(9/8)$，与总熵产的直接积分一致。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5　题解。** 对称率使 $\pi=(1/3,1/3,1/3)$ 满足详细平衡，每边 $c_{ij}=k/3$。于是 $h=(3\varepsilon,-3\varepsilon,0)$，
$$
\|h\|_\pi^2=\frac{9\varepsilon^2+9\varepsilon^2}{3}=6\varepsilon^2,
\qquad
\mathscr D(h)=\frac k3(36\varepsilon^2+9\varepsilon^2+9\varepsilon^2)=18k\varepsilon^2.
$$
取 $\delta=3|\varepsilon|$。定理 5.6 将 $\sigma$ 夹在 $18k\varepsilon^2/(1+\delta)$ 与 $18k\varepsilon^2/(1-\delta)$ 之间；将 $D$ 夹在 $3\varepsilon^2/(1+\delta)$ 与 $3\varepsilon^2/(1-\delta)$ 之间。对 $\varepsilon\ne0$ 相除并让 $\delta\to0$，得 $\sigma/D\to6k$。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1　题解。** 以 $1\to2\to3\to1$ 为环方向，正反率比之积为 $(2/1)(3/2)(u/3)=u$，故亲和力为 $\log u$。定理 6.3 表明详细平衡恰在 $u=1$。由 $12$ 与 $23$ 两边上的详细平衡，$\pi_2=2\pi_1,\ \pi_3=\tfrac32\pi_2=3\pi_1$；归一化得 $\pi=(1,2,3)/6$。当 $u\ne1$ 时不存在详细平衡，真正的稳态上总熵产率严格正。顶点流量守恒使环上三个顺向净流等于同一个 $J$。命题 6.4 给出 $\sigma(\pi)=J\log u$，所以 $J$ 与 $\log u$ 同号：$u>1$ 时顺向，$u<1$ 时逆向。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2　题解。** 写 $\pi=(x,y,z)$。按顺向净流相等，
$$
4x-y=2y-z=2z-x.
$$
前一等式得 $z=3y-4x$，后一等式得 $3z=2y+x$。解得 $y=(13/7)x,\ z=(11/7)x$，所以
$$
\pi=(7,13,11)/31,\qquad J=4x-y=15/31.
$$
三条边的顺逆率比相乘为 $4\cdot2\cdot2=16$，故亲和力为 $\log16$，稳态熵产率为 $J\log16=(15/31)\log16$。该结果也能从每条稳态流独立核对：三条流量比依次为 $28/13,26/11,22/7$，它们的乘积确为 $16$。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3　题解。** 将第一环三个顶点的流量守恒式相加，环内边的贡献两两抵消，所以唯一的跨环边 $3\to4$ 的稳态净流为零，即 $\pi_4=3\pi_3$。对第一个环内的平移对称率，三个顶点取相同质量会使各顶点的流入等于流出；第二个环也一样。于是取每个第一环状态质量 $c$、每个第二环状态质量 $3c$，桥上也守恒。归一化得 $c=1/12$，由命题 6.1 这就是唯一稳态。两个环的共同顺向净流依次为 $(2-1)/12=1/12$、$(1-3)/4=-1/2$；亲和力依次为 $3\log2$、$-3\log3$。桥无净流，故命题 6.4 给出
$$
\sigma(\pi)=\frac14\log2+\frac32\log3 .
$$
第二环净流为负只表示净流方向与所选正向相反，其亲和力也为负，故它的产熵贡献仍为正。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4　题解。** 稳态 $\pi=(1/3,1/3,1/3)$。在每个顶点，顺向项对 $\sigma_{\mathrm{keep}}$ 的贡献是 $2p_i\log2$，逆向项是 $p_i\log(1/2)$。合计为 $(\sum_i p_i)\log2=\log2$。由主方程直接算得
$$
\dot p=(-5/6,\,1/6,\,2/3),\qquad r=(3/2,\,1,\,1/2).
$$
于是
$$
-\dot D=-\sum_i\dot p_i\log r_i=\frac{5\log3-\log2}{6}.
$$
逐边核对：在 $1\to2,2\to3,3\to1$ 上，正反流量对依次为 $(1,1/3),(2/3,1/6),(1/3,1/2)$。因此总熵产是
$$
\sigma=\frac23\log3+\frac12\log4-\frac16\log(2/3)
=\frac56\log6,
$$
恰等于上述两项之和。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5　题解。** 新率仍在同一双向图上为正。新的稳态候选流 $\pi_i k_{ij}^*$ 等于旧的 $\pi_j k_{ji}$，恰与旧流翻转，所以新净流为 $-J_{ij}^\pi$。原稳态净流的顶点和为零，新和也为零，故 $\pi$ 仍是稳态；连通性又保证唯一。逐条边，
$$
\log\frac{k_{ij}^*}{k_{ji}^*}
=-\log\frac{k_{ij}}{k_{ji}}+2(\log\pi_j-\log\pi_i).
$$
沿闭环求和，最后一项消去，故每个环路的亲和力都变号。总熵产率可以用命题 6.4 得到：净流与亲和力同时变号，乘积不变。也可直接看定义 5.3，每对正、反稳态流量交换，所以净流和其对数比都变号。

这里的率确实对应稳态下的时间反转：令 $D_\pi=\operatorname{diag}(\pi_i)$，由于 $\pi Q=0$，新生成矩阵的对角元也满足 $Q_{ii}^*=Q_{ii}$，从而 $Q^*=D_\pi^{-1}Q^{\mathsf T}D_\pi$。将相似变换代入指数的幂级数，得到 $(e^{tQ^*})_{ij}=\pi_j(e^{tQ})_{ji}/\pi_i$。这正是原过程在稳态下已知后一个时刻位于 $i$、追问此前位于 $j$ 的条件概率；逐个间隔应用此式，有限时刻的联合律也按相反时间次序读取。

</div>


## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 平衡等式为 $\pi_1\alpha=\pi_2\beta$，联合 $\pi_1+\pi_2=1$ 得 $\pi=(\beta,\alpha)/(\alpha+\beta)$。因此 $s_{12}=\log(\pi_1\alpha/(\pi_2\beta))=0$，且 $s_{21}=0$。任一允许路径上所有增量都为零。只算跳率的比值 $\log(\alpha/\beta)$ 会遗漏初末状态权重；式 (7.2) 已把这部分望远镜差计入。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 两独立时钟的均值分别为 $3,1$。恰一次顺跳等于 $N_+=1,N_-=0$，概率 $3e^{-4}$，熵产 $\log3$；恰一次逆跳概率 $e^{-4}$，熵产 $-\log3$。期望收集所有路径而非只收集这两种，所以由 $\mathbb E(N_+-N_-)=3-1=2$ 得 $\mathbb E\Sigma_1=2\log3$。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 对 $l\ge0$，两种配对 $(N_+,N_-)=(l+k,l)$ 和 $(l,l+k)$ 的 Poisson 质量之比为
$$
\frac{(aT)^{l+k}(bT)^l\,l!(l+k)!}
     {(aT)^l(bT)^{l+k}\,(l+k)!l!}=(a/b)^k.
$$
两种情况的公因子 $e^{-(a+b)T}$ 已约去。对所有 $l\ge0$ 求和仍是这个常比，且分母正（$l=0$ 项已正）。同一个 $k$ 的指数因子也等于 $e^{k c}$。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 记 $w_p,w_q$ 为以 $p,q$ 起始时的路径密度。等待因子照样抵消，故 $w_p(\gamma)=e^{\widetilde\Sigma(\gamma)} w_q(\Theta\gamma)$。对 $\gamma$ 积分，$\int e^{-\widetilde\Sigma}w_p=\int w_q(\Theta\gamma)=1$。但倒放把 $p$ 的路径分布与从 $q$ 开始的参考路径分布联系起来；通常 $p\ne q$，且反向计算时边界项应交换 $p,q$。因此需要比较两个不同分布，不能直接把它写成定理 7.3 中同一稳态分布的正负概率比。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 由两时钟独立且 $\operatorname{Var}(\operatorname{Pois}(u))=u$，
$$
\operatorname{Var}(\Sigma_T)=T(a+b)(\log(a/b))^2.
$$
在 $a\ne b$ 时总量标准差为 $|\log(a/b)|\sqrt{a+b}\,\sqrt T$，单位时间总量的标准差为同一常数乘 $T^{-1/2}$。当 $a=b$，跳数仍随机，但 $c=0$，熵产恒为零，方差公式也给零。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答。** 每一行的和都等于 $a e^{-\theta c}+b e^{\theta c}-(a+b)$，因此全一向量为严格正的右特征向量。加常数倍单位矩阵后仍正，Perron–Frobenius 定理识别出此特征值就是 $g(\theta)$。取 $\theta=1/2$，两项均为 $\sqrt{ab}$，所以 $g(1/2)=2\sqrt{ab}-a-b=-(\sqrt a-\sqrt b)^2$，与 (7.5) 的直接计算一致。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答。** 非对角项 $k_{ij}e^{-s_{ij}}=\pi_j k_{ji}/\pi_i$ 正是倒放跳率。其离开率总和为 $\pi_i^{-1}\sum_{j\ne i}\pi_j k_{ji}=\lambda_i$，最后用到稳态方程 $\pi Q=0$，所以对角项也吻合。对于 $a\ne b$ 的均匀环，$L_{1/2}$ 行和为 $-(\sqrt a-\sqrt b)^2<0$，不满足马尔可夫生成元的行和为零，尽管非对角项仍非负。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答。** 由 (8.4)，严格正熵产率给 $g'(0)<0$，所以存在 $\epsilon\in(0,1)$，使 $0<\theta\le\epsilon$ 时 $g(\theta)<0$。若 $\epsilon<\theta<1$，将 $\theta$ 写成 $\epsilon,1$ 之间的严格凸组合；由凸性、$g(\epsilon)<0$ 与 $g(1)=0$，仍有 $g(\theta)<0$。反之在详细平衡下 $s_{ij}=0$，$\Sigma_T$ 恒为零，故指数矩为一，$g$ 恒为零。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答。** 若 $a=b$，熵产恒零，所求为 $0$。否则将 (8.5) 的阈值设为零，取 $\theta=1/2$，给上界 $2\sqrt{ab}-(a+b)$。令 $k=\lfloor T\sqrt{ab}\rfloor$，若 $N_+=N_-=k$ 则熵产为零，所以所求概率不少于
$$
e^{-(a+b)T}(abT^2)^k/(k!)^2 .
$$
它的对数除以 $T$ 为
$$
-(a+b)+\frac{k}{T}\log\frac{abT^2}{k^2}+\frac{2k}{T}
             +O\!\left(\frac{\log k}{T}\right)
\longrightarrow -(a+b)+2\sqrt{ab}.
$$
这里 $k/T\to\sqrt{ab}>0$，Stirling 公式适用且对数项趋零。上下界一致即得结论。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答。** 由凸性、$g(0)=0$ 与 (8.4)，切线给出 $g(\theta)\ge -J\theta$。于是 $-\theta J-g(\theta)\le0$ 对所有 $\theta$ 成立，$\theta=0$ 达到零，故 $I(J)=0$。由 (8.6)，$I(-J)=I(J)+J=J$。这两个恒等式是凸变换的代数结论；要把 $I$ 识别为一般事件的实际指数，还须建立与上界相配的概率下界，不是只验证两个点的代数值就够了。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**解。** $I_g(T)=X_T-X_0$ 恒成立，因而稳态期望是零。设初态为 $0$，令 $p(t)=\mathbb P(X_t=1\mid X_0=0)$，则 $p'=k(1-p)-kp=k-2kp$，$p(0)=0$，所以 $p(T)=(1-e^{-2kT})/2$。从 $1$ 出发变到 $0$ 的概率一样。于是 $I_g(T)^2$ 的期望就是异态概率 $(1-e^{-2kT})/2$，这也是方差。它有界，除以 $T$ 趋于零；这和 $g$ 为顶点函数 $f(i)=i$ 的差一致。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**解。** 局部漂移改为 $j_{g'}=j_g+Qf$，稳态均值不变，因为 $\pi Q=0$。令 $\pi f=\sum_i\pi_i f(i)$，则 $h_{g'}=h_g-f+\pi f$ 既满足所需泊松方程又有零均值，故为唯一解。于是
$$
g'_{ij}+h_{g'}(j)-h_{g'}(i)
=g_{ij}+h_g(j)-h_g(i),
$$
即校正后完全相同。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**解。** 环的每点总流入率与流出率均为 $3$，故 $\pi$ 均匀。三个局部率分别为 $j_g(A)=2,j_g(B)=-1,j_g(C)=0$，故 $\overline j_g=1/3$。给 $h_g$ 取 $h_g(A)=1/3,h_g(B)=-1/3,h_g(C)=0$。每条顺向边校正后均为 $1/3$，逆向均为 $-1/3$，于是每点校正后的漂移是 $2/3-1/3=1/3$。该函数也有零均值，故确是命题 9.1 的解。每点局部平方率为 $2(1/3)^2+(1/3)^2=1/3$，对三个均匀稳态权重求和仍为 $1/3$。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**解。** 稳态概率均为 $1/3$，故边电导是 $1/3,2/3,4/3$，电导倒数之和为 $3+3/2+3/4=21/4$。若只计第一条边，绕行增量为 $1$，公式 9.4 给方差率 $2/(21/4)=8/21$。若每条顺向通过都计 $1$，绕行增量变为 $3$，方差率乘上 $3^2$，得到 $24/7$。二者不能按「多算三条边就乘三」来换算，因为长时各净边流之间有关联。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**解。** 若路径总流只依赖端点，闭走法与同一端点的零步走法有一样的总流，故闭走法之和为零。反过来，从固定根 $i_0$ 出发，定义 $f(i)$ 为到 $i$ 的一条走法之和。两条到同一终点的走法可以将第二条逆放后拼成闭走法，故结果不依赖走法，此处用上了增量反对称。把一条边 $i\to j$ 接在到 $i$ 的走法末尾，得 $f(j)=f(i)+g_{ij}$，所以所有路径之和皆为端点函数差。最后由定理 9.2，顶点函数差恰是长时方差率为零的条件。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** 每点只有一条顺向和一条逆向边，每点的总流出率与总流入率相同，故均匀分布对所有 $F$ 是稳态。平均净流是 $k(e^{F/2}-e^{-F/2})$，在零点的导数为 $k$。基准时两个方向都可由相互独立的率 $k$ 的 Poisson 时钟构造，净跳数是两计数之差，方差为 $2kT$，所以长时方差率为 $2k=2L$。这里把整个环上的一切顺、逆跳都计入了同一个总流。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** 令 $Z(F)=\sum_i\pi_i e^{F f(i)}$，取 $\pi_i(F)=\pi_i e^{F f(i)}/Z(F)$。对允许边，
$$
\pi_i(F)k_{ij}(F)
=c_{ij}a_{ij}(F)e^{F(f(i)+f(j))/2}/Z(F)
=\pi_j(F)k_{ji}(F),
$$
其中用到基准详细平衡和 $a_{ij}=a_{ji}$。于是它满足详细平衡，且由连通性是唯一稳态；每条边净流对所有允许的 $F$ 都是零。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** 只有一条无向边，$c_{01}=\pi_0 k=k/2$。取 $g_{01}=1$，跳跃项是 $k/2$。局部漂移 $j_g=(k,-k)^\mathsf T$ 是 $Q$ 的特征向量，特征值 $-2k$，故
$$
\int_0^\infty\langle j_g,P_t j_g\rangle_\pi\,dt
=\int_0^\infty k^2e^{-2kt}\,dt=k/2.
$$
二者抵消，$L=0$。这与两状态下所有反对称边增量都只是端点函数差吻合。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** 在固定边序 $(AB,BC,CA,BD,DA)$ 下，两个环流向量是 $z^1=(1,1,1,0,0)^\mathsf T$、$z^2=(1,0,0,1,1)^\mathsf T$。设 $Z$ 以它们为列；它们张成零散度边空间：在 $C,D$ 各自两条边的流必须相等，$A,B$ 的守恒再决定共用边流等于二者之和。由于电导皆为 $1$，校正场是原始增量在零散度空间的普通正交投影，原始增量与校正量之差是顶点函数差。并且 $Z^\mathsf T g^a$ 是 $\mathbb R^2$ 中的第 $a$ 个单位向量 $e_a$，所以 $\widehat g^a=Z(Z^\mathsf T Z)^{-1}e_a$。由此得
$$
L=(Z^\mathsf T Z)^{-1}
=\begin{pmatrix}3&1\\1&3\end{pmatrix}^{-1}
=\frac18\begin{pmatrix}3&-1\\-1&3\end{pmatrix}.
$$
负的非对角项只说明一股力可令另一条计数方向上的流减小；耗散是总二次型。其两个特征值 $1/4,1/2$ 均正，故没有矛盾。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** 未扰动时计数差由两个独立 Poisson 时钟给出，长时方差率 $a+b$。扰动后依然是均匀稳态，平均流为 $a e^{(\gamma+1/2)F}-b e^{(\gamma-1/2)F}$，在零点的导数为 $(a+b)/2+\gamma(a-b)$，并非 $(a+b)/2$。虽然乘上的对称因子是 $e^{\gamma F}$，正反率比也按 $e^F$ 改变，但基准已经有环流 $a-b\ne0$，不满足详细平衡，对称扰动可以在一阶直接改变既有净流。

</div>


## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** 定义
$$
j(x,t)=e^{-t/\tau}j_0(x)-\frac{\kappa}{\tau}\int_0^t e^{-(t-s)/\tau}u_x(x,s)\,ds .
$$
它满足第二式与初值。令 $R=c u_t+j_x$，则
$$
\tau R_t+R=c(\tau u_{tt}+u_t)+(\tau j_t+j)_x
=cD u_{xx}-\kappa u_{xx}=0 .
$$
由 $R(\cdot,0)=0$ 得 $R=0$，即第一式也成立。若没有初始兼容条件，这个同一计算只能给 $R(t)=e^{-t/\tau}R(0)$，并不保证准确的能量守恒。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** $D=\kappa/c=4$，$v=\sqrt{D/\tau}=4$。由（11.4），$\lambda_\pm=-2\pm 2\sqrt{1-4\xi^2}$。故 $\xi=1$ 时为 $-2\pm2i\sqrt3$，$\xi=2$ 时为 $-2\pm2i\sqrt{15}$。零波数给空间平均温度恒定，而平均热流以 $e^{-4t}$ 乘其初值；后一结论需从原通量方程取平均。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** 取任一非零 $u$，令 $j=\pm\sqrt{c\kappa/\tau}\,u$，则 $\sqrt{\tau/\kappa}|j|=\sqrt c\,|u|$，使推导中的平方差恰为零。此时 $e=c u^2$，$|u j|=\sqrt{c\kappa/\tau}u^2=v e$。所以若要对所有实数点值统一控制同一个 $|p|/e$，常数不能小于 $v$；这个代数取等检验本身不是关于某一特定初始脉冲达到何处的结论。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** 将给定解与零解比较。任取 $x_*>R+vt$，选 $\delta>0$ 足够小使 $x_*-vt-\delta>R$，于是比较定理的整个初始区间上都一致，结论给 $u,j$ 在时刻 $t$ 的 $x_*$ 处均为零。左边用对称的不等式 $x_*<-R-vt$，得到所求支撑界。若只给初始温度为零而初始通量有非零梯度，第一式随即给 $u_t(x,0)=-j_x(x,0)/c$，该处可以立即从零开始改变。控制温度的传播锥需要完整初值，而不能只看初始温度。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** 此时重根为 $-1/(2\tau)$，所以振幅形如 $(A+Bt)e^{-t/(2\tau)}$。由给定的振幅和时间导数初值解得 $A=0,B=1$，故振幅为 $t e^{-t/(2\tau)}$。可选 $j_0(x)=-(c/\xi)\sin(\xi x)$；其导数为 $-c\cos(\xi x)$，所以 $-j_0'/c$ 正是振幅一的初始余弦温度速度。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解。** 若 $u_0=U$、$j_0=J$ 为常数，空间梯度恒零。于是 $u_\tau=u_F=U$，$j_F=0$，$q=j_\tau=J e^{-t/\tau}$。设周期长为 $L$，则
$$
\|q\|_{L^2(0,\infty;L^2)}^2=LJ^2\int_0^\infty e^{-2t/\tau}dt=LJ^2\tau/2 .
$$
温度误差恒零，因为这个初始通量没有散度，不改变局部守恒；热流却保留了一份 $\sqrt{\tau/2}\|J\|_2$ 的时空初层。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解。** $u_F=e^{-Dk^2 t}\sin(kx)$，所以 $j_F=-\kappa k e^{-Dk^2t}\cos(kx)$，$(j_F)_t=\kappa D k^3 e^{-Dk^2t}\cos(kx)$。利用 $\|\cos(k\,\cdot)\|_2^2=\pi$ 得
$$
L_t=\frac1\kappa\int_0^t \kappa^2 D^2 k^6\pi e^{-2Dk^2s}\,ds
=\frac{\kappa D\pi k^4}{2}(1-e^{-2Dk^2t}).
$$
而 $\|(u_0)_{xx}\|_2^2=\pi k^4$，故随 $t\to\infty$ 正好达到定理给的上界。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解。** 写 $d=D\xi^2$。对固定 $d$，$\sqrt{1-4\tau d}=1-2\tau d-2\tau^2d^2+O(\tau^3)$，故
$$
\lambda_{\mathrm{slow}}=-d-\tau d^2+O(\tau^2),\qquad
\lambda_{\mathrm{fast}}=-1/\tau+d+O(\tau).
$$
若快根系数为 $B$，由初始条件有 $B=(-d A-\lambda_{\mathrm{slow}} A)/(\lambda_{\mathrm{fast}}-\lambda_{\mathrm{slow}})$，分子是 $O(\tau)$、分母的模为 $O(\tau^{-1})$ 且有同阶下界，故 $B=O(\tau^2)$。这里 Taylor 展开的无量纲量是 $\tau D\xi^2$。若波数随 $\tau$ 增大，甚至可进入判别式为负的区间，不能把固定波数的展开用作全频率一致估计。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解。** 令 $C_*=L_\infty$，$K_*=(B+\sqrt{B^2+cC_*})/c$，则（12.4）给 $N_T\le\tau K_*$。在命题证明的积分不等式中去掉两个非负末态项，再令 $T\to\infty$，得
$$
\|\widetilde q\|_{L^2(0,\infty;L^2)}\le
\tau\sqrt{\kappa(2B K_*+C_*)}.
$$
用（12.3）加回指数初层，$q$ 的时空范数至多为这个界加上 $\sqrt{\tau/2}\|q_0\|_2$。准备好初值即 $q_0=0$ 时，没有指数初层且 $B=0$，得到 $O(\tau)$；未准备但初值及其导数一致有界时，虽仍有修正量的 $O(\tau)$ 界，总通量误差通常只能保证 $O(\sqrt\tau)$。练习 12.1 表明后一阶确可取到。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解。** 这个比较轨道是零，真实温度只有一个余弦模，设为 $u_\tau=a(t)\cos x$。因为 $j_0'=\cos x$，有 $a(0)=0,a'(0)=-1$。对充分小的 $\tau$，令 $\lambda_{\mathrm{slow}},\lambda_{\mathrm{fast}}$ 为（11.4）在 $D=\xi=1$ 的两根，解得
$$
a(t)=\frac{e^{\lambda_{\mathrm{fast}} t}-e^{\lambda_{\mathrm{slow}}t}}
{\lambda_{\mathrm{slow}}-\lambda_{\mathrm{fast}}}.
$$
$\tau\lambda_{\mathrm{fast}}\to-1$、$\tau\lambda_{\mathrm{slow}}\to0$，且 $\tau(\lambda_{\mathrm{slow}}-\lambda_{\mathrm{fast}})\to1$。故 $a(\tau)/\tau\to e^{-1}-1\ne0$。因 $\|\cos\|_2=\sqrt\pi$，即使这里初始通量和它的导数都有界，温度误差在 $t=\tau$ 仍有非零的一阶项，统一的 $O(\tau)$ 幂次不能一般提高。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解答 13.1。** 非零计数为 $N_{12}=N_{23}=N_{32}=N_{21}=N_{13}=1$。分别用出边次数减入边次数，得到 $(1,0,-1)$，即起点加一、终点减一。若再增加 $3\to1$，新增散度为 $(-1,0,1)$，故总散度归零。经验流还要各除以 $T$，所以端点误差量级为 $1/T$。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解答 13.2。** 新率取 $c/p$ 和 $c/(1-p)$，因为平稳时各自乘以相应停留率都为 $c$，净流为零。总指数代价为
$$
\Phi(c,pa)+\Phi(c,(1-p)b).
$$
仅在 $c=pa=(1-p)b$ 时两项同时为零，也即 $p=b/(a+b)$、$c=ab/(a+b)$。这恰是原链的平稳比例及其两向流量。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解答 13.3。** 要最大化 $cR-K_0(e^c-1)$，其导数为 $R-K_0 e^c$、二阶导数严格负。因 $R>K_0$，最优 $c=\log(R/K_0)>0$。代入得上界
$$
\exp[-T(R\log(R/K_0)-R+K_0)].
$$
即使某些时刻的实际总跳率远小于 $K_0$，也仍可使用这一个统一界；它不是对特定链计数分布的精确等式。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解答 13.4。** $\mu$ 为零的起点不能有正流，否则对应的 $\Phi(a,0)=+\infty$；故正流只能从 $i$ 发出。其他状态现在没有出流，平衡又不允许有入流，所以从 $i$ 发出的流也全为零。代价只剩 $\sum_j\Phi(0,k_{ij})=\sum_j k_{ij}$。初态为 $i$ 时，等到 $T$ 仍没有任何跳跃的概率恰为 $e^{-T\sum_j k_{ij}}$，该事件的占用和流正好就是目标值，指数一致。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解答 13.5。** 两状态都吸收意味着边集为空，且 $q=0$ 自动平衡，逐边和为空和，形式上对所有 $\mu$ 都给零代价。但从状态 $1$ 出发永远停在那里，所以除了 $\mu=\delta_1$ 外，远离该点的邻域的概率始终为零，对应无限代价。公式的下界证明需要能将目标引入同一强连通改率模型；断图中改变已有正边的率不能产生不存在的通路。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解答 14.1。** 令 $G(z)=\sqrt{az}-\sqrt{b(1-z)}$，则 $G(z_*)=0$。在 $z_*$，两项的根值都是 $\sqrt{ab/(a+b)}$，所以 $G'(z_*)=(a+b)/(2\sqrt{ab/(a+b)})$。由 Taylor 展开，
$$
J(z)=\frac{(a+b)^3}{4ab}(z-z_*)^2+O(|z-z_*|^3).
$$
两侧都从这个平方项起步，是因为先有差值 $G$ 在平稳点为零，再取平方。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解答 14.2。** $\pi=(1/3,1/3,1/3)$、每条无序边的电导为 $1/3$，故 $J(\mu)=(\sqrt{\mu_1}-\sqrt{\mu_2})^2+(\sqrt{\mu_2}-\sqrt{\mu_3})^2$。指定 $\mu$ 时，两条边都接一个零占用站点，故 $q^\circ$ 全为零；能量为 $1/2+1/2=1$。这并不强迫原始有限时间轨道完全没有换站，只是在给定占用极限下，最省代价的单位时间流量极限为零。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解答 14.3。** 对同一个 $\mu$，两条链使用同一个 $u_i=\sqrt{\mu(i)/\pi(i)}$。按无序边求差，
$$
J_2(\mu)-J_1(\mu)=\sum_{\{i,j\}}(c^{(2)}_{ij}-c^{(1)}_{ij})(u_i-u_j)^2\ge0.
$$
取等充要条件是在每一条电导严格增加的边上 $u_i=u_j$；电导未变的边没有额外要求。提高边速度压制了端点比率不同的异常占用，并不是所有指定占用都会严格变稀有。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解答 14.4。** 流平衡使各边的目标流只能都等于同一个 $c\ge0$。记 $d_i=\mu(i)k_i>0$，最小化 $\sum_i\Phi(c,d_i)$。对 $c>0$ 导数为 $\sum_i\log(c/d_i)$，从负无穷严格升到正无穷，所以唯一最小在 $c=(\prod_i d_i)^{1/m}$。代入后对数项的和为零，得 $J(\mu)=\sum_i d_i-mc$。此时的几何平均用整条环上的所有基准流，而没有成对反向边可局部平均。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解答 14.5。** 对每对邻态，两方向的基准依次为 $a/3,b/3$，交换后的流为 $b/3,a/3$。一对的代价为
$$
\Phi(b/3,a/3)+\Phi(a/3,b/3)=\frac{a-b}{3}\log(a/b).
$$
共有三对，总代价 $(a-b)\log(a/b)$。均匀占用本来就是平稳占用，可以选择原方向流得到代价零，所以单看占用的速率是零。若 $a=b$，互换没有改变流，联合代价也为零。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

取 $r_i=e^{-\theta u_i}$。对每条正边，$e^{\theta(u_j-u_i)}r_j=r_i$，故
$$
 (L_\theta r)(i)=(\lambda_i-\lambda_i+\theta c)r_i=\theta c\,r_i .
$$
这个向量严格正，所以 $\psi=\theta c$ 是主特征值。新的速率乘子 $e^{\theta(u_j-u_i)}r_j/r_i$ 等于 1；变化只来自路径的端点和确定项 $cT$，不需要改动动力学。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

$L_\theta$ 每一行的和都等于
$\psi=a(e^\theta-1)+b(e^{-\theta}-1)$，故 ${\bf1}$ 是主右特征向量。Doob 速率是 $a_\theta=ae^\theta$ 和 $b_\theta=be^{-\theta}$。每点的总入率和总出率相等，因而平稳分布仍为均匀分布。总顺跳率为 $a_\theta$，逆跳率为 $b_\theta$，电流的均值除以 $T$ 得 $a_\theta-b_\theta=\psi'(\theta)$。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

按 $0,1$ 排列，
$$
 L_\theta=\begin{pmatrix}-1&1\\1&-1+\theta\end{pmatrix},
 \qquad\psi(\theta)=\frac{-2+\theta+\sqrt{\theta^2+4}}{2}.
$$
最大根给出 $r=(1,1+\psi)^\mathsf T>0$，矩阵对称使归一化左向量为 $r^\mathsf T/(r^\mathsf T r)$，故 $\pi^{\rm dr}_1=(1+\psi)^2/(1+(1+\psi)^2)$。令 $A=1+\psi$ 与 $\Delta=\sqrt{\theta^2+4}$，则 $A+A^{-1}=\Delta$ 和 $A-A^{-1}=\theta$。于是
$$
 \pi^{\rm dr}_1=\frac{A}{A+A^{-1}}
           =\frac12\left(1+\frac{\theta}{\Delta}\right)=\psi'(\theta).
$$
当 $\theta>0$ 时，驱动链确实会提高在状态 1 的停留比例。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

均匀替代链的 $\tilde\pi$ 仍均匀，目标为
$$
 \theta(\alpha-\beta)
  -\alpha\log(\alpha/a)+\alpha-a
  -\beta\log(\beta/b)+\beta-b .
$$
两偏导分别是 $\theta-\log(\alpha/a)$ 和 $-\theta-\log(\beta/b)$，所以驻点为 $(ae^\theta,be^{-\theta})$。Hessian 对角元为 $-1/\alpha,-1/\beta$ 且非对角元为零，整个正象限上严格凹；驻点正，故它是唯一全局极大点。代入得 $a(e^\theta-1)+b(e^{-\theta}-1)$。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

令 $P_T^{\rm dr}=e^{TQ^{\rm dr}}$；端点联合质量与 $\nu_i P_T^{\rm dr}(i,j)r_i/r_j$ 成正比。有限不可约连续时间链的 $P_T^{\rm dr}(i,j)$ 收敛到 $\pi^{\rm dr}_j$：例如任一固定正时间的转移矩阵严格为正（沿有限正边路径且停留适当时间的概率为正），其 Perron–Frobenius 分解给出整数倍时间的收敛，剩余有界时段由平稳性和随机矩阵的最大范数收缩控制。归一化后极限为
$$
 \frac{\nu_i r_i}{\sum_h \nu_h r_h}\,
 \frac{\pi^{\rm dr}_j/r_j}{\sum_h\pi^{\rm dr}_h/r_h}
 =\frac{\nu_i r_i}{\sum_h\nu_h r_h}\,\frac{\ell_j}{\sum_h\ell_h}.
$$
驱动链的端点极限是 $\nu_i\pi_j^{\rm dr}$。第 3 题非零 $\theta$ 时 $r_0\ne r_1$，两个状态都有正的驱动质量；将其按 $1/r_j$ 重加权确会改变终点边际，所以两种端点极限不同，即使 $\nu$ 是点质量也是如此。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

用向量 $(\sqrt{q^+},-\sqrt{q^-})$ 和 $(\sqrt{q^+}b_+,\sqrt{q^-}b_-)$ 的 Cauchy–Schwarz 不等式：
$$
 j^2\le(q^++q^-)(q^+b_+^2+q^-b_-^2).
$$
第一个向量非零，所以取等要求第二个向量是其倍数，即 $b_+=-b_-$。约束把这个倍数唯一固定为 $j/(q^++q^-)=j/s$（$j=0$ 时两者皆零）。故最小值为 $j^2/s$。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

对 $|x|<1$ 积分几何级数 $1/(1-x^2)$，得 $\operatorname{artanh}x=\sum_{n\ge0}x^{2n+1}/(2n+1)$。取 $x=j/s$，乘 $2sx$ 得
$$
 j\log(q^+/q^-)=\frac{2j^2}{s}+\frac{2j^4}{3s^3}
               +2s\sum_{n\ge2}\frac{(j/s)^{2n+2}}{2n+1}.
$$
各个附加项非负，若 $j\ne0$，四次项严格为正。于是 $\sigma=2C$ 当且仅当每条边 $j_e=0$，也就是 $\pi_i k_{ij}=\pi_j k_{ji}$ 对每条边都成立。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

用两个独立泊松时钟，速率分别为 $a,b$，顺钟鸣响走一步顺时针，逆钟鸣响走一步逆时针。它实现题给链；$m\ge3$ 保证两向邻点不重合。故
$$
 J_T=N_a(T)-N_b(T),\qquad
 \operatorname{Var}(J_T)=T(a+b),\qquad j_d=a-b.
$$
均匀 $\pi$ 下每边净流和活动度为 $(a-b)/m,(a+b)/m$，所以 $C=(a-b)^2/(a+b)$。当 $a\ne b$，更强的活动度界恰为真实方差，熵版本严格较小，因为 $\sigma>2C$。当 $a=b$ 时，两个带分母的表达式不适用；取近相等的非平衡速率，熵界与真实方差之比 $2C/\sigma$ 趋于 1。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

将各跳的状态差首尾相加，$J_T=u(X_T)-u(X_0)$，所以 $|J_T|\le\max u-\min u$。平稳性使两项同分布，因此均值为零。例取两态互跳速率均为 1，$u(0)=0,u(1)=1$，平稳分布各半。跃迁数是明确速率 1 的泊松计数；奇数次时端点不同，否则相同。由泊松生成函数，奇数概率为 $(1-e^{-2T})/2$。于是 $J_T^2$ 的期望即此概率，且均值为零，方差对 $T>0$ 严格为正。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

各边的环向净流均为 $2$，每点的流出与流入差为零。选 $\pi_i=1/3$，令对应的跃迁率等于流量乘 $3$，该链不可约，且这个 $\pi$ 满足平衡方程。只记第一条边时 $j_d=2$。其余各边虽不直接记录，仍贡献维持扰动的路径信息，具体为
$$
 C=\frac{4}{4}+\frac{4}{8}+\frac{4}{12}=\frac{11}{6},
 \qquad \sigma=2\bigl[\log 3+\log(5/3)+\log(7/5)\bigr]=2\log7 .
$$
故两下界依次为 $24T/11$ 和 $4T/\log7$。第一条较大，对应记录同一电流时可用更精细的活动度和净流量信息。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

详细平衡给 $2\pi(0)=3\pi(1)$，归一后 $\pi=(3/5,2/5)$。生成元矩阵为 $\begin{pmatrix}-2&2\\3&-3\end{pmatrix}$，迹负五、行列式零，故 $-L$ 的谱隙为五。$\pi_{\min}=2/5$，于是 (17.4) 给 $2\le\alpha_*\le10$。由定理 17.2，任意概率密度均有 $H(P_tf)\le e^{-2t}H(f)$；这个指数是由比较所得的保守速率，并非已求出最佳速率。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

当 $x\ne y$，跳率为 $c\pi(y)$，所以 $\pi(x)q(x,y)=c\pi(x)\pi(y)$ 对称，满足详细平衡。对均值零的 $g$ 有 $Lg=-cg$，常函数为零核。因此将归一密度 $f$ 写成 $1+(f-1)$，后项均值零，即得 $P_tf=1+e^{-ct}(f-1)$。这是以权 $1-e^{-ct}$ 与 $e^{-ct}$ 混合两个概率密度 $1,f$，熵凸性与 $H(1)=0$ 给 $H(P_tf)\le e^{-ct}H(f)$，所以 $\alpha_*\ge c$。此界适用于含零值的初态，因 $s\log s$ 在零处的延拓仍凸。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

这里
$$
 -L=\begin{pmatrix}1&-1&0\\-1&2&-1\\0&-1&1\end{pmatrix}.
$$
直接相乘可知 $(1,1,1),(1,0,-1),(1,-2,1)$ 分别为零、一、三的特征向量，线性无关，故列完全部特征值。谱隙一、$\pi_{\min}=1/3$，所以 $1/3\le\alpha_*\le2$。取 $f_\varepsilon=1+\varepsilon(1,0,-1)$，$|\varepsilon|<1$ 则为正归一密度。其二阶熵曲率非零，且扰动方向的谱值为一；定理 17.3 的 Taylor 比值极限正好为二。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

对严格正密度，逐项微分两次可得
$$
 \frac{d^2}{ds^2}H(f_s)=
 \sum_x \pi(x)\frac{(g(x)-f(x))^2}{f_s(x)}\ge0 .
$$
若 $f\ne g$，严格正 $\pi$ 使至少一项严格为正，因而在整个 $0<s<1$ 上严格凸；若两密度相同则是常函数。允许零值时，可将每个密度与常密度一以小权混合得到严格正密度，再让小权趋零，由有限和的连续性保持凸性。重置链的半群混合公式随可测密度成立，故凸性给同一指数界。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

新生成元为 $L'=bL$，详细平衡的原 $\pi$ 仍成立。新 Dirichlet 形式为 $b\mathcal E$，而方差和熵不变，所以定义中的两个比值逐一乘 $b$，各自下确界也乘 $b$。另一方面 $e^{tL'}=e^{btL}=P_{bt}$，故单位时间尺度变化并不改变轨道，只改变沿轨道行进的速度。若不区分跳率的时间规范，同一条抽象链就可能被报告成两个数值不同的指数常数，不能直接比较。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

此时 $a=3$，线性方程给 $P_tf=(1+0.6e^{-6t},1-0.6e^{-6t})$，因为常向量的谱值为零、反对称方向的生成元谱值为 $-6$。记 $u_t=0.6e^{-6t}$，则
$$
 H(f_t)=\tfrac12[(1+u_t)\log(1+u_t)+(1-u_t)\log(1-u_t)].
$$
定理 18.1 给最优统一熵指数速率 $4a=12$。该特定初态的熵在长时间也以首项 $(0.6)^2 e^{-12t}/2$ 衰减，但最优统一结论依赖对全部密度的证明，而非只看这一条轨道。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

两因子各自最优常数为四、八，故由 (18.5) 整体为四。令 $f_\varepsilon(x,y)=1+\varepsilon(-1)^x$，$0<|\varepsilon|<1$，它对均匀积测度为严格正归一密度。由于只依赖第一坐标，整体的耗散及熵等于第一因子的相应数值。由定理 18.1 的展开，比值当 $\varepsilon\to0$ 时趋于四，故该列密度证实整体常数不能更大。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

联合均值为一，四个输入中两个取 $1+\varepsilon$、两个取 $1-\varepsilon$。记
$$
 h_\varepsilon=\tfrac12[(1+\varepsilon)\log(1+\varepsilon)
                          +(1-\varepsilon)\log(1-\varepsilon)] .
$$
联合熵就是 $h_\varepsilon$。固定任一坐标后，另一坐标的函数值仍是 $1+\varepsilon,1-\varepsilon$（可能调换顺序），均值一，所以两个条件熵各恒为 $h_\varepsilon$，其平均和为 $2h_\varepsilon$。若 $\varepsilon\ne0$，$h_\varepsilon>0$，于是 (18.3) 严格；若为零则两侧都零。每个边缘密度恒为一，边缘熵均零，但非零 $\varepsilon$ 时联合熵严格为正，所以单从边缘熵无法识别这份坐标依赖。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

各因子归一，所以乘积归一。将 $\log f=\sum_i\log g_i$ 代入并逐坐标求和，其余因子的期望均为一，得 $\operatorname{Ent}_\Pi(f)=\sum_i H_{\pi_i}(g_i)$。固定其他坐标时 $f=g_i\prod_{j\ne i}g_j(x_j)$，由齐次熵的缩放关系，该坐标的条件熵恰为 $H_{\pi_i}(g_i)\prod_{j\ne i}g_j(x_j)$。取其余坐标平均，仍为原单坐标熵。因此 (18.3) 两侧相等。对应的 Dirichlet 形式有相同的齐次缩放关系；固定其他坐标后，该坐标耗散为 $\mathcal E_i(g_i,\log g_i)\prod_{j\ne i}g_j(x_j)$，求平均及求和给整体耗散 $\sum_i\mathcal E_i(g_i,\log g_i)$。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

单坐标有两个特征函数 $1$ 与 $(-1)^{x_i}$，对应 $-L_i$ 的谱值零和 $2a$。对每个坐标集合 $S$ 取函数 $\prod_{i\in S}(-1)^{x_i}$，这些函数在均匀积测度下彼此正交，共 $2^m$ 个构成整空间的一组基。乘积链的生成元是坐标生成元的和，故对应 $-\mathcal L$ 的谱值为 $2a|S|$，最小正值为 $2a$。由 $\pi_{\min}=2^{-m}$，(17.4) 给粗略下界 $2a/2^m$；定理 18.4 与 18.1 却给精确常数 $4a$，恒等于两倍谱隙，不随 $m$ 变。粗略下界按维数指数趋零，但真实衰减率未退化。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**19.1 解。** 所有速率同乘 $s$ 不改变详细平衡的概率，电导则全部乘 $s$。在 (19.3) 中取 $m_0=M_0=1$、$\ell=u=s$，上下界相同，故新常数恰为 $s\alpha$。直接由齐次变分式，新的耗散为 $s\mathcal D_c(f)$，分母熵不变，对正非常数函数的比值全部乘 $s$，其下确界也精确乘 $s$。两种计算吻合。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**19.2 解。** 对 $\pi$，极小参照值为 $\pi(f)=(1+3)/2=2$，所以
$$
 \operatorname{Ent}_\pi(f)=\tfrac32\log3-2\log2 .
$$
对 $\nu$，极小参照值为 $\nu(f)=1/4+9/4=5/2$，所以
$$
 \operatorname{Ent}_\nu(f)=\tfrac94\log3-\tfrac52\log(5/2) .
$$
两点的测度比依次为 $1/2,3/2$，故 $m_0=1/2,M_0=3/2$。核对时，固定 $a=2$，有 $\operatorname{Ent}_\nu(f)\le\sum_x\nu(x)D(f(x),2)\le(3/2)\operatorname{Ent}_\pi(f)$；固定 $a=5/2$，有 $\operatorname{Ent}_\nu(f)=\sum_x\nu(x)D(f(x),5/2)\ge(1/2)\operatorname{Ent}_\pi(f)$。这给出对具体表达式的严谨比较，而无需近似对数读数。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**19.3 解。** 参考链电导为 $1/2$，由定理18.1 其修正常数为四。保持电导不变，目标跳率应满足 $(1/4)\widetilde q(0,1)=1/2$、$(3/4)\widetilde q(1,0)=1/2$，所以分别为二和 $2/3$。测度比范围 $[1/2,3/2]$，电导比为一，于是
$$
 8/3\le\widetilde\alpha\le8 .
$$
目标生成元的负矩阵特征值为零和两速率之和 $8/3$，所以定理17.3 的上界为 $2\lambda=16/3$，比八更紧。相应已证区间为 $[8/3,16/3]$，没有求出精确最优常数。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**19.4 解。** 未归一权重为 $1/2,1/4$，总和 $3/4$，故 $\nu=(2/3,1/3)$。实际测度比分别为 $4/3,2/3$，所以 $m_0=2/3,M_0=4/3$。只按势振幅 $\log2$ 得到的通用倍数为 $1/2,2$，较不精细。若 $\widetilde c\ge c/2$，下侧电导系数 $\ell=1/2$，(19.3) 用实际 $M_0$ 给
$$
 \widetilde\alpha\ge\frac{1/2}{4/3}\alpha=\frac38\alpha,
$$
而势振幅的通用估计只给 $\widetilde\alpha\ge\alpha/4$。两种都能保证指数衰减，但保留归一化后的实际测度比会更紧。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**19.5 解。** 平衡分布不变时熵分母相同；电导增加使每个非负的逐边耗散项都不减小，所以修正常数的下确界也不减小。作为等号例子，取两个独立对称双状态链，双向速率为一与二。由定理18.1，两因子的常数为四、八；由定理18.4，乘积链最优常数为四。把第二因子的双向速率从二增加至三，乘积平衡分布仍为均匀分布，第二坐标方向的电导增加，第一坐标方向不变。但新的两个因子常数为四、十二，乘积链仍为四。故确实有电导严格增加而总体最佳熵速率保持的实例。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**20.1 解。** 此时三函数值为 $1,1/10,\exp(-10)$。三份耗散为
$$
 \Phi(1,\exp(-10))=10(1-\exp(-10)),
$$
$$
 \Phi(1,1/10)=\tfrac9{10}\log10,\qquad
 \Phi(1/10,\exp(-10))=(1/10-\exp(-10))(10-\log10).
$$
后两项之和不超过 $\log10+1<4$（因为 $\exp(3)>10$）；前一项大于九（因为 $\exp(-10)<1/10$）。因此端点耗散大于两段耗散之和的两倍。对平方差，二边路径的 Cauchy–Schwarz 允许系数二；本例表明该系数不能原样用于乘积型熵耗散。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**20.2 解。** 记三个点为 $0,1,2$。每条目标边用于自身对应的参考边，权重贡献为一；也用于缺失边 $\{0,2\}$ 长为二的路径，贡献为二。目标电导为一，故两条目标边的拥塞比均为三，即 $B=3$。取 $g(0)=0,g(1)=1,g(2)=2$，参考电导能量为
$$
 (1-0)^2+(2-1)^2+(2-0)^2=6,
$$
目标电导能量为前两项之和二。因此 $\mathcal E_c(g,g)=3\mathcal E_{\widetilde c}(g,g)$，确实取等；对这两个具体图，所选路径的平方能量比较常数已经最优。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**20.3 解。** 上一题得到 $B=3$，这里 $M/m=2/(1/2)=4$，所以
$$
 \mathcal D_c(f)\le3\cdot4\mathcal D_{\widetilde c}(f)
                 =12\mathcal D_{\widetilde c}(f).
$$
证明中用了对数差商在 $[1/2,2]$ 的全程界。任意正归一密度的最小值可能任意接近零，即使状态集有限，此区间的下界也不会自动成立。反例 20.2 还说明，在相同的三点图对上不可能存在不依赖密度动态范围的直接耗散比较常数。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**20.4 解。** 设 $a>b>0$，由积分 Cauchy–Schwarz，
$$
 (a-b)\int_b^a s^{-1}ds\ge\left(\int_b^a s^{-1/2}ds\right)^2
        =4(\sqrt a-\sqrt b)^2 .
$$
若 $a<b$ 交换两数，若相等两边均零。取 $b=1,a=1+\epsilon$ 且 $\epsilon>0$ 趋于零。因为 $\sqrt{1+\epsilon}-1=\epsilon/(\sqrt{1+\epsilon}+1)$，比值为
$$
 \frac{\Phi(1+\epsilon,1)}{(\sqrt{1+\epsilon}-1)^2}
 =(\sqrt{1+\epsilon}+1)^2\frac{\log(1+\epsilon)}\epsilon\longrightarrow4.
$$
这证明非常数正数对可以任意接近等号，所以常数不能一概提高。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**20.5 解。** 参考图为三点完全图，平衡概率均为 $1/3$、每条电导为一，故每条有向跳率为三。参考生成元对任一函数 $g$ 满足 $L_cg(i)=3\sum_{j\ne i}[g(j)-g(i)]=9(\pi(g)-g(i))$，所以均值零空间的负生成元特征值为九，谱隙 $\lambda=9$。由正文的粗 Gross 型估计，可取
$$
 \beta=\pi_{\min}\lambda/4=(1/3)\cdot9/4=3/4.
$$
目标平衡权重同为均匀，故 $M_0=1$；习题20.2 已证 $B=3$。于是 (20.7) 给 $\widetilde\alpha\ge4(3/4)/(3\cdot1)=1$。因此任意目标链初始概率密度 $f$ 均有 $H(P_tf)\le\exp(-t)H(f)$。此结果只是有严格证明的统一下界，不等于目标最佳常数的计算。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1 解。** 每个完整周期的积分为三；余下长度 $r$ 的时间中，有效速率为三的部分长度为 $\min(r,1)$。因此
$$
 \int_0^{2n+r}a(s)ds=3n+3\min(r,1),
 \qquad H(f_{2n+r})\le H(f_0)e^{-3n-3\min(r,1)}.
$$
完整周期 $t=2n$ 时指数为 $-3n=-(3/2)t$，故平均指数率为 $3/2$。在周期后半段不增加耗散积分，但前半段已经积累的指数收缩仍保留。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2 解。** 当 $c(t)=1/(1+t)$ 时，$\int_0^t c(s)ds=\log(1+t)$，代入精确二态公式和熵界有
$$
 p(t)-\tfrac12=\frac1{4(1+t)^2},
 \qquad H(f_t)\le\frac{H(f_0)}{(1+t)^4}.
$$
初始熵为 $H(f_0)=\tfrac34\log(3/2)+\tfrac14\log(1/2)$。这一衰减在原始时间中是幂函数，并非固定率的指数函数。若改取 $c(t)=1/(1+t)^2$，累积积分为 $1-1/(1+t)$，故
$$
 \lim_{t\to\infty}(p(t)-\tfrac12)=\tfrac14e^{-2}>0 .
$$
尽管每个有限时刻的速率均为正，但由于总运行速率有限，系统不必趋于平衡。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3 解。** 第一列的共同下界是 $1/2$，第二列的共同下界是 $1/4$。在分解 (21.3) 中，$\delta\rho(y)$ 在每列都不能超过该列最小值，所以 $\delta\le3/4$；取共同成分正好为这两个列最小值时达到上界，即 $\delta=3/4$、$\rho=(2/3,1/3)$。每行减去 $(1/2,1/4)$ 后得到剩余矩阵 $\operatorname{diag}(1/4,1/4)$，除以 $1-\delta=1/4$ 得 $Q=I$，确为随机矩阵。因此对任意 $\mu$、严格正 $\nu$，
$$
 H(\mu P\mid\nu P)\le\tfrac14H(\mu\mid\nu).
$$

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4 解。** 此时 $e^{-2\tau}=1/2$，故 $k=1/4$。按先 $P_{12}$ 后 $P_{23}$ 的顺序，显式矩阵乘法给出
$$
 P=\begin{pmatrix}
 3/4&3/16&1/16\\
 1/4&9/16&3/16\\
 0&1/4&3/4
 \end{pmatrix}.
$$
每行及每列的和都为一，故 $\pi P=(1/3,1/3,1/3)=\pi$。第二列最小值为 $3/16=k(1-k)$，所以 (21.5) 给出的系数为 $1-3/16=13/16$，即 $H(\mu P\mid\pi)\le(13/16)H(\mu\mid\pi)$。这只是经过明确公共成分证明的收缩上界，而非断言它是最优常数。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5 解。** 原顺序下，从状态一出发，第一半段以概率 $1/4$ 到状态二，后半段再以概率 $1/4$ 从状态二到状态三，故总概率为 $1/16$。反过来，第一半段只开放边二、三，起在状态一的概率保持在状态一；后一半段只开放边一、二，最多到状态二，故到状态三的概率为零。具体地，
$$
 (P_{12}P_{23})(1,3)=1/16,\qquad
 (P_{23}P_{12})(1,3)=0 .
$$
两乘积有不同矩阵元，因此不交换；即使每段速率同样大小、时间同样长，转移效果仍可能依赖时间顺序。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**22.1 解。** 若 $\mu_t=\pi_t$ 在整段成立，则前向方程及瞬时详细平衡给 $\dot\pi_t=\pi_tL_t=0$ 几乎处处。由于 $\pi_t$ 连续可微，所以必为常函数，与假定移动矛盾。若只在某一时刻相等，则 $f_t=1$，(22.1) 的逐边差为零，且 $\mu_t-\pi_t=0$，故收支右侧为零。此时概率自身瞬时无净变化，但参考仍可能移动。例如二态模型在 $s$ 时刻有 $p(s)=r(s)$ 且 $\dot r(s)\ne0$，则误差导数为 $\dot g(s)=-\dot r(s)\ne0$，随后误差非零。相对熵在相等时取最小值零且一阶导数为零，并不意味着沿移动参考继续保持零；由 (22.7)，小误差一般带来二次量级的正熵。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**22.2 解。** $A(u,t)=2(t-u)$，代入 (22.4) 后初值项为零，其余项为
$$
 \sqrt{H_t}\le\frac1{\sqrt2}\int_0^t e^{-(t-u)}e^{-u}du
 =\frac{te^{-t}}{\sqrt2}.
$$
所以 $H_t\le t^2e^{-2t}/2$；再由 Pinsker 界得到 $\|\mu_t-\pi_t\|_1\le te^{-t}$。虽然参考仍有时间依赖，但其移动速率趋零而松弛率保持为正，故以上两种距离均趋零。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**22.3 解。** 当前参考的两个对数导数为 $\dot r/r$ 和 $-\dot r/(1-r)$，分母均至少 $1/4$，故 $B_0=(1/20)/(1/4)=1/5$ 可用。二态生成元的非零特征值为 $-\lambda=-2$，由 (17.4) 有修正常数至少 $\pi_{\min}\lambda\ge(1/4)\cdot2=1/2$，可取 $a_0=1/2$。由 (22.5) 及 Pinsker，
$$
 \limsup_{t\to\infty}\sqrt{H_t}\le\frac{2\sqrt2}{5},
 \quad \limsup_{t\to\infty}\|\mu_t-\pi_t\|_1\le\frac45.
$$
这意味着 $\limsup|p-r|\le2/5$。而直接使用 (22.6)，得到更好的 $\limsup|p-r|\le(1/20)/2=1/40$。一般熵法保守的瞬时常数和绝对值界牺牲了部分信息；二态误差的闭合方程能更直接地利用本模型结构。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**22.4 解。** 将参数代入周期解，得
$$
 p_{\rm per}(t)=\tfrac12+\tfrac15\sin t-\tfrac1{10}\cos t,
 \qquad g_{\rm per}(t)=-\tfrac1{20}\sin t-\tfrac1{10}\cos t .
$$
误差最大绝对值为 $\sqrt{(1/20)^2+(1/10)^2}=1/(4\sqrt5)$。由于 $r(t)\in[1/4,3/4]$，(22.7) 对整个周期给
$$
 H((1-p_{\rm per},p_{\rm per})\mid(1-r,r))
 \le\frac{(1/(4\sqrt5))^2}{(1/4)(3/4)}
 =\frac1{15}.
$$
这一上界统一覆盖每个时刻，并不声称在最大误差时刻恰好等于实际相对熵。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**22.5 解。** 此时 $\dot r=\varepsilon$、$g(0)=0$，由 (22.6) 或直接解常系数方程得到
$$
 g(t)=-\frac{\varepsilon}{\lambda}(1-e^{-\lambda t}),
 \qquad |g(t)|\le\frac{|\varepsilon|}{\lambda}
                   (1-e^{-\lambda T})\quad(0\le t\le T).
$$
对 $\lambda t\gg1$ 的合法时间区间，偏差接近常值 $-\varepsilon/\lambda$，正负符号与参考移动方向相反。只要 $\varepsilon\ne0$，线性参考 $r_0+\varepsilon t$ 随 $t$ 足够大就会越过零或一，不再定义概率分布，也使某条跃迁率变成负数，故不能把有限时间模型直接延拓到无穷远来宣称长期概率误差极限。$\varepsilon=0$ 时参考恒定，给定初态一直处在平衡。

</div>

## 第二十三章

[返回第二十三章习题](23_adiabatic_markov_tracking_and_thermodynamic_metric.md#233-习题)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** 此时 $e(0)=-\varepsilon u_0$。对于 $0<\varepsilon<1$，选择 $s_\varepsilon=(2\varepsilon/\gamma)\log(1/\varepsilon)$，它在充分小的 $\varepsilon$ 下属于 $[0,1]$，且趋于零。代入指数因子得 $e^{-\gamma s_\varepsilon/(2\varepsilon)}=\varepsilon$，于是第一项对所有 $s\ge s_\varepsilon$ 至多 $\varepsilon^2\|u_0\|_0$。区间内的非齐次误差本来就为 $O(\varepsilon^2)$，故两项都在二阶。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** 令 $d=P-r+\varepsilon r'/\lambda$。由 $\varepsilon P'=\lambda(r-P)$ 得
$$
        d'=-(\lambda/\varepsilon)d+(\varepsilon/\lambda)r'',\qquad d(0)=0.
$$
变常数得
$$
 |d(s)|\le\frac{\varepsilon}{\lambda}\|r''\|_\infty
    \int_0^s e^{-\lambda(s-v)/\varepsilon}\,dv
  \le \frac{\varepsilon^2}{\lambda^2}\|r''\|_\infty .
$$
这里 $\varepsilon$ 取足够小是为了保证给定初始 $P(0)$ 是合法概率，不是代数估计额外需要的步骤。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** 设新时间 $\tau$ 下参数为 $s(\tau)$，则新度量速度为 $v(\tau)=\ell(s(\tau))s'(\tau)$，积分 $\int_0^1v(\tau)\,d\tau=\int_0^1\ell(s)\,ds=:L$。由 Cauchy–Schwarz，$\int_0^1v(\tau)^2\,d\tau\ge L^2$。令
$$
                   \tau(s)=\frac1L\int_0^s\ell(u)\,du
$$
并求逆，因 $\ell>0$ 得到严格递增的可微逆函数；$s'(\tau)=L/\ell(s(\tau))$，新速度恒为 $L$，恰取等号。这个优化只改变沿同一轨迹的走法，并没有改变电导状态的集合；若 $\ell$ 为 $C^1$，逆参数为 $C^2$，足以保持前章给定的 $C^1$ 生成元和 $C^2$ 参考分布。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** 见 (23.3)，新的零总质量解为 $u_s/c(s)$。在固定 $s$ 的零均值函数空间上，新 $D_s$ 为 $c(s)D_s$，逆为 $D_s^{-1}/c(s)$，所以新度量为 $g_s/c(s)$。由于 $\pi_s'$ 不变，这与改变路径的时间参数不同：后一操作还需用链式法则改变切向量。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** $r'=2\pi b\cos(2\pi s)$，而 $r(1-r)=1/4-b^2\sin^2(2\pi s)$。在 $|b|$ 充分小的范围内，倒数为 $4+O(b^2)$，误差对 $s$ 一致。故
$$
  \int_0^1 g_s(\pi_s',\pi_s')\,ds
      =\frac{16\pi^2b^2}{\lambda}\int_0^1\cos^2(2\pi s)\,ds+O(b^4)
      =\frac{8\pi^2b^2}{\lambda}+O(b^4).
$$
(23.6) 先在固定 $b$ 下给出关于 $\varepsilon$ 的领先系数；上式再展开那个系数。此题没有声称两个参数任意联动时，原有 $O(\varepsilon^2)$ 可丢弃。

</div>

## 第二十四章

[返回第二十四章习题](24_periodic_markov_currents_and_no_pumping.md#244-习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** 将 $\varepsilon p'(s,i)=-\sum_j J^\varepsilon_{ij}$ 对 $i\in A$ 求和。$A$ 内每条边正、反两项抵消，跨出的边只有从 $x$ 到 $y$ 的一条，所以 $\varepsilon p'(s,A)=-J^\varepsilon_{xy}(s)$。在 $[s_0,s_1]$ 积分给所求差。若区间为整周期，$p(s_0,A)=p(s_1,A)$，因此桥的净流严格为零。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解。** 令 $G$ 为连续函数 $x\mapsto1/(1+2F(x))$ 的一个原函数。则由链式法则
$$
             I_0=\int_0^1G'(x(s))x'(s)\,ds=G(x(1))-G(x(0))=0.
$$
由慢驱动展开只能得 $I^\varepsilon=O(\varepsilon)$，不能把误差项当成恒零。若 $F$ 不恒定，相对电导一般也不固定，命题 24.1 不能据此使用。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解。** 节点三的无源条件仍给 $j_{23}=j_{31}=b$，节点一给 $j_{12}=b-x'$。环路上的势差和为
$$
             (b-x')/a+b/c+b/d=0,\qquad
             b=\frac{x'}{1+a(1/c+1/d)} .
$$
若 $a$ 固定，分母为常数，领先流按周期积分为零。另一方面此时全部边权固定，所以命题 24.1 给任意存在周期概率解的正 $\varepsilon$ 下，每条边的周期净流都严格为零。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解。** 竖直边 $dx=0$，积分别为零。下侧边向右贡献 $(x_+-x_-)\mathcal W(a_-)$；上侧边向左贡献 $-(x_+-x_-)\mathcal W(a_+)$。总值
$$
         (x_+-x_-)
            \left(\frac{1}{1+2a_-}-\frac{1}{1+2a_+}\right)>0
$$
因为 $\mathcal W$ 递减；反向即反号。这里只得到分段光滑路径的积分，没有把控制正则性所需的误差估计重复用于有角的协议。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解。** 用 $j_{xy}/C_{xy}=r_s(x)-r_s(y)$，然后将每条边分成两个端点项，有
$$
     \sum_{\{x,y\}}\frac{j_{xy}^2}{C_{xy}}
       =\sum_x r_s(x)\sum_y j_{xy}
       =-\sum_x r_s(x)\pi_s'(x).
$$
由 $r_s=-D_s^{-1}(\pi_s'/\pi_s)$，右端为 $g_s(\pi_s',\pi_s')$。$D_s^{-1}$ 在零均值子空间上正定，所以这个值非负，并且当且仅当 $\pi'_s=0$ 时为零。在图连通的约定下，也可从代价零推出每条边势差零，再用零均值条件推出 $r_s=0$。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解。** 对每个 $i\in[r,s]$，有 $L\eta_i=j_{i-1}-j_i$。把式子从 $r$ 加到 $s$，内部的 $j_r,\ldots,j_{s-1}$ 各出现一正一负，故
$$
 \frac d{dt}\mathbb E\sum_{i=r}^s\eta_i
 =\mathbb E j_{r-1}-\mathbb E j_s .
$$
全链取 $r=1,s=n$，右侧等于 $\alpha-m_1(t)-[m_n(t)-\beta]$。当 $n=1$ 时两次出现的平均都是同一个 $m_1$，正是两个储槽共同改变这个点的结果。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解。** 若交换改变状态，被交换的是 $01$ 和 $10$，乘积律给两者都乘以 $\rho(1-\rho)$，其他坐标不变，且边速率正反相同。左储槽翻转从空到满时是 $a\rho$，反向 $a(1-\rho)$；两个状态的权重分别是 $u(1-\rho),u\rho$，其中 $u$ 是其余占据的共同权重。正反加权速率同为 $au\rho(1-\rho)$。右端用 $b$ 得到同样比较。于是任意正 $a,b$ 均不改变该可逆稳态，不要求 $a=b$。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解。** 令各点独立，初始 Bernoulli 参数取为 $\bar m_i+c\sin(\pi i/D)$。例如 $0<|c|<\min(\alpha,\beta,1-\alpha,1-\beta)$ 即保证这些参数都在 $(0,1)$；任何仍使参数落在 $[0,1]$ 的更大 $c$ 也可以。初始平均误差只有第一模态，因而 $\|v(t)\|_2/\|v(0)\|_2=e^{-\lambda_1t}$，所需时间
$$
 t_{1/2}=\frac{\log 2}{4\sin^2(\pi/(2D))}.
$$
这里初始乘积性只是构造平均的办法，不意味着之后仍是乘积律。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解。** 内部边上的瞬时净流改为 $c_i(\eta_i-\eta_{i+1})$。稳态连续性方程给各边相同的 $J$，各段落差因此是左端 $J/a$、第 $i$ 条内部边 $J/c_i$、右端 $J/b$。将落差相加等于 $\alpha-\beta$，先得
$$
 J=\frac{\alpha-\beta}{\,a^{-1}+b^{-1}+\sum_{k=1}^{n-1}c_k^{-1}\,}
$$
再沿左端累计至第 $i$ 点：
$$
 \bar m_i=\alpha-J\left(a^{-1}+\sum_{k=1}^{i-1}c_k^{-1}\right).
$$
当 $i=1$ 时内部和为空；当 $n=1$ 时所有内部和都为空。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解。** 合并后 $q(0,1)=\alpha+\beta$，$q(1,0)=2-\alpha-\beta$，故稳态满概率 $m=(\alpha+\beta)/2$。一个连接两状态的通道在稳态必有零净流，因此合并后的熵产为零。但原左通道单独的加粒子净流是 $\alpha(1-m)-(1-\alpha)m=\alpha-m=(\alpha-\beta)/2$；原右通道是其负。两个有标签的通道分别乘上化学势式的对数比后相加，得
$$
 \sigma=\frac{\alpha-\beta}{2}\,[\ell(\alpha)-\ell(\beta)],
$$
当 $\alpha\ne\beta$ 时严格为正。相同的状态顺序没有记录粒子来自哪个储槽，正是合并造成的信息损失。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解。** 右储槽不动第 1、2 点（$n\ge3$）；左储槽把 $\eta_1\eta_2$ 的条件平均改成 $\alpha\eta_2$。内部共享边 $(1,2)$ 的交换保持乘积，$(2,3)$ 则把观测改成 $\eta_1\eta_3$。其他内部边都不改变它。因此
$$
 L(\eta_1\eta_2)=\alpha\eta_2+\eta_1\eta_3-2\eta_1\eta_2 .
$$
取稳态期望，得到 $H_{0,2}+H_{1,3}-2H_{1,2}=0$。其中平均乘积部分为 $\bar m_0\bar m_2+\bar m_1\bar m_3-2\bar m_1\bar m_2=-d^2$，故 $C_{0,2}+C_{1,3}-2C_{1,2}=d^2$，且 $C_{0,2}=0$。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解。** 先由 (26.3) 算到 $p_{11}=11/48$，再从 $\bar m_1=28/48,\bar m_2=20/48$ 扣除 $p_{11}$，得 $p_{10}=17/48,p_{01}=9/48$；剩下 $p_{00}=11/48$。从 $10$ 离开的速率分别为向 $01$ 的 $1$、向 $00$ 的 $1/4$、向 $11$ 的 $1/4$。流出为 $(17/48)(3/2)$；流入为 $9/48+(3/4)(11/48)+(3/4)(11/48)$，两者都是 $51/96$。最后
$$
 \mathbb P(\eta_2=1\mid\eta_1=1)=\frac{11/48}{28/48}=\frac{11}{28}<\frac5{12}.
$$
这给出负协方差的一个直接概率解释。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解。** 代入 $d=(\beta-\alpha)/D$，再用
$$
 \binom{D+1}{4}=\frac{(D+1)D(D-1)(D-2)}{24}
$$
消去一个 $D$ 和 $D-1$，得到题设修正。若 $\alpha+\beta=1$，则 $\rho(x)=1/2+\delta(x-1/2)$，
$$
 \int_0^1\rho(x)(1-\rho(x))\,dx
 =\frac14-\delta^2\int_0^1(x-1/2)^2\,dx
 =\frac14-\frac{\delta^2}{12}.
$$
再减去 (26.5) 的 $\delta^2/12$，极限为 $1/4-\delta^2/6$。同端点 $\delta=0$ 时回到密度一半的独立 Bernoulli 值 $1/4$。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解。** $-u''=\sin(\pi x)$ 的零 Dirichlet 解为 $u=\pi^{-2}\sin(\pi x)$，故核配对是 $\pi^{-2}\int_0^1\sin^2(\pi x)\,dx=1/(2\pi^2)$。在 (26.6) 中它要乘以 $-\delta^2$，并加上 $\int_0^1 f(x)^2\rho(x)(1-\rho(x))\,dx$，这两项之和才是极限方差。计算只使用二阶矩和 Green 方程，不需要也没有证明分布极限为高斯。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解。** 设 $d_*=(\beta-\alpha)/R$。上一章的恒流给 $\bar m_i=\alpha+d_*r_i$。向左的内部一步使平均减少 $d_*$，而从 $i=1$ 走向虚拟左槽时，变化虽是 $\alpha-\bar m_1=-d_*/a$，乘速率 $a$ 后仍是 $-d_*$；右端相应为 $b(\beta-\bar m_n)=d_*$。于是非相邻时，平均乘积在带权两坐标算子下仍调和；相邻时仅有向外两步，平均乘积的带权差为 $-d_*\bar m_{i+1}+d_*\bar m_i=-d_*^2$，协方差要补上 $d_*^2$。

检验候选 $C_{ij}=-A r_i s_j$。内部重用线性；左虚拟取 $r_0=0$，有 $a(r_1-r_0)=1$，右虚拟取 $s_D=0$，有 $b(s_n-s_D)=1$，恰好保持每个外侧带权一步的差。相邻格点处两项向外的差合计 $A(s_{i+1}+r_i)=A(R-1)$。因此 $A=d_*^2/(R-1)$，而 $n\ge2$ 与 $a,b>0$ 保证 $R-1>0$。允许步的权重都为正，沿降低 $i$ 的路径通到边界，齐次最大值原理与定理 26.1 一样，保证唯一。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**27.1　解。** 第一步的功是 $E_1(x_0)-E_0(x_0)$，热是 $E_1(x_1)-E_1(x_0)$；第二步的功是 $E_2(x_1)-E_1(x_1)$，热是 $E_2(x_2)-E_2(x_1)$。加和消去中间项，得 $E_2(x_2)-E_0(x_0)$。反向先在 $E_2$ 下由 $x_2$ 转 $x_1$，再在 $x_1$ 把 $E_2$ 换成 $E_1$；然后在 $E_1$ 下走回 $x_0$，在 $x_0$ 把 $E_1$ 换成 $E_0$。两个反向换参都在与正向相同的状态处进行，故各自做功反号，$W_{\rm R}=-W$。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**27.2　解。** 令 $v=e^{-\beta\Delta}$。正向在 $W=0,\Delta$ 上分别概率 $1/2,1/2$；反向在 $W_{\rm R}=0,-\Delta$ 上分别为 $1/(1+v),v/(1+v)$。正向指数平均为 $(1+v)/2=Z_1/Z_0$，反向指数平均为 $2/(1+v)=Z_0/Z_1$。两项概率比分别为 $(1+v)/2$ 和 $(1+v)/(2v)$，正是 $e^{-\beta\Delta F}$ 与 $e^{\beta(\Delta-\Delta F)}$。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**27.3　解。** 第一次能量不变，故无功；第一核使 $x_1=0$ 恒成立，所以第二次改能级也不改变当前能量。于是 $W=0$，指数平均为一。但 $Z_0=2$、$Z_2=1+1/2=3/2$，比值为 $3/4$。第一次乘指数后仍为 $\pi_1=(1/2,1/2)$，但 $\pi_1K_1=(1,0)\ne\pi_1$；正是这一步无法用平稳性消去。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**27.4　解。** 保持 $\pi_j$ 不变意味着 $\sum_y\pi_j(y)K_j(y,x)=\pi_j(x)$，因此 $K_j^*(x,y)=\pi_j(y)K_j(y,x)/\pi_j(x)$ 非负且每行和为一。对非零的正向转移，
$$
 K_j^*(x_j,x_{j-1})
   =\frac{\pi_j(x_{j-1})}{\pi_j(x_j)}K_j(x_{j-1},x_j),
$$
正向核除以正确的反向核，便仍是 $\pi_j(x_j)/\pi_j(x_{j-1})$。$K_j^*=K_j$ 当且仅当逐边有详细平衡，所以只有这时可直接用相同的矩阵作为反向核。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**27.5　解。** 由严格凸的 $w\mapsto e^{-\beta w}$，Jensen 不等式取等号当且仅当 $W$ 几乎处处是常数。若常数为 $c$，(27.1) 给 $e^{-\beta c}=e^{-\beta\Delta F}$，故 $c=\Delta F$。反之立即有等号。在详细平衡时，(27.2) 给 $W-\Delta F=0$ 恰对应路径概率比为一；支持已经相同，故等价于 $P_{\rm F}=P_{\rm R}^\dagger$。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**28.1　解。** (27.2) 即 $\log(P/Q)=\beta(W-\Delta F)$。对 $P$ 求期望得到 $D_{\rm KL}(P\Vert Q)=\beta(\mathbb E_{\rm F}W-\Delta F)$。对负对数在 $Q$ 下求期望，则为 $-\beta(\mathbb E_Q W-\Delta F)$。这里 $W$ 是对齐在正向路径坐标上定义的功，反读时 $W=-W_{\rm R}$；故 $D_{\rm KL}(Q\Vert P)=\beta(\mathbb E_{\rm R}W_{\rm R}+\Delta F)$。两式中的自由能差符号分别对应正、反向协议。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**28.2　解。** 有 $e^{-a}=1/3$，于是 (28.2) 的单状态归一二阶矩等于 $5/4$。$24$ 个状态相乘后，一条轨迹的相对方差为 $(5/4)^{24}-1$。由 (28.1)，相对均方根不超过 $0.10$ 等价于
$$
 n\ge100\big[(5/4)^{24}-1\big].
$$
所以最小整数是 $\lceil100[(5/4)^{24}-1]\rceil=21076$。这个数针对独立正向样本的均方根，不是一次抽样误差的确定上界。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**28.3　解。** $\widehat R_n$ 正且无偏，严格凸性给
$$
 \mathbb E[-\beta^{-1}\log\widehat R_n]
    \ge -\beta^{-1}\log\mathbb E\widehat R_n
    =-\beta^{-1}\log R=\Delta F .
$$
等号要求 $\widehat R_n$ 几乎处处常数。在有限状态和独立同分布抽样下，$\operatorname{Var}\widehat R_n=\operatorname{Var}(e^{-\beta W})/n$，所以这与单轨迹权重恒定等价；再由指数平均等式，常值对应 $W=\Delta F$。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**28.4　解。** 写 $v=e^{-u}>0$，则 $g''(u)=v/(1+v)^2\le1/4$，因为 $(1+v)^2-4v=(1-v)^2\ge0$。二阶差分等于
$$
 \int_0^\delta[g'(s+\delta+h)-g'(s+h)]\,dh
 =\int_0^\delta\int_0^\delta g''(s+h+k)\,dk\,dh
 \le \delta^2/4.
$$
合并全部相互独立的状态与段，对数归一二阶矩至多 $Nm\delta^2/4=Na^2/(4m)$。因此任取 $m\ge\max(1,\lceil Na^2/4\rceil)$ 都足以保证单路径相对方差不超过 $e-1$；这是上界推得的充分条件，不一定是最小所需段数。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**28.5　解。** 每段核为单位阵，所以整条路径的状态恒等于初态 $x_0$。所有做功项变成 $E_j(x_0)-E_{j-1}(x_0)$，望远镜相加就是 $E_m(x_0)-E_0(x_0)$，与一次突变相同。单位阵仍保持每个 $\pi_j$，因此指数平均等式依然成立；命题 28.2 另外假定每段独立重抽，这里没有满足，不能套用其方差上界。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**解。** 令 $Q=A\Sigma-D$。已知 Lyapunov 等式给 $Q^{\mathsf T}=\Sigma A^{\mathsf T}-D=-Q$，所以 $A=(D+Q)\Sigma^{-1}$。用 $\nabla\pi=-\pi\Sigma^{-1}x$，得到 $j=-Q\Sigma^{-1}x\,\pi$。对 $j$ 求散度时，得到 $-\pi\operatorname{tr}(Q\Sigma^{-1})$ 与 $\pi(Q\Sigma^{-1}x)^{\mathsf T}\Sigma^{-1}x$ 两项；前者由对称与反对称矩阵的迹配对为零，后者由反对称二次型为零。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**解。** 正放有 $X_h=F_hX_0+\xi$，其中 $\xi$ 与 $X_0$ 独立。于是 $\operatorname{Cov}(X_0,X_h)=\Sigma F_h^{\mathsf T}$，而 $X_h$ 的协方差为 $\Sigma$。联合高斯回归给 $F_h^*=\Sigma F_h^{\mathsf T}\Sigma^{-1}$。故 $A^*=\Sigma A^{\mathsf T}\Sigma^{-1}$，它与 $A^{\mathsf T}$ 相似；转置不改特征多项式，所以 $A^*$ 与 $A$ 有相同的谱。它们相同的谱不等于同一个路径分布。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**解。** 由两协方差的共同首项可知 $C_h-C_h^*=O(h^2)$，而 $(C_h^*)^{-1/2}$ 的算子范数是 $O(h^{-1/2})$。因此白化后的矩阵 $M=I+(C_h^*)^{-1/2}(C_h-C_h^*)(C_h^*)^{-1/2}$ 与恒等相差 $O(h)$。它是对称正定，可对本征值 $\lambda$ 应用 $\lambda-1-\log\lambda=(\lambda-1)^2/2+O(|\lambda-1|^3)$。对固定维数下的全部本征值求和后，协方差项就是 $O(h^2)$，除以 $h$ 的极限为零。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**解。** 两核有相同协方差 $(1-e^{-2d_0h})I$，均值差是 $-2e^{-d_0h}\sin(qh)Jx$。因 $|Jx|=|x|$、$\mathbb E|X_0|^2=2$，均值 KL 的期望为 $4e^{-2d_0h}\sin^2(qh)/(1-e^{-2d_0h})$。它为零恰在 $h=m\pi/|q|$，$m$ 为正整数。小 $h$ 时 $\sin^2(qh)\sim q^2h^2$、$1-e^{-2d_0h}\sim 2d_0h$，故散度除时间趋于 $2q^2/d_0$。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**解。** 右乘 $\Sigma^{-1}$ 给
$$
 A=\begin{pmatrix}1/2&-q\\q/4&3\end{pmatrix},\qquad
 j/\pi=(q x_2,-q x_1/4)^{\mathsf T}.
$$
与法向 $(x_1/4,x_2)$ 的点积为零。$Q^{\mathsf T}D^{-1}Q=q^2\operatorname{diag}(1/3,1/2)$，故再与 $\Sigma^{-1}$ 相乘取迹为 $(1/12+1/2)q^2=7q^2/12$。逆向运动时 $q$ 改符号，但熵产生率保持相同。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解。** 给定 $X_0=x$ 的条件均值为 $e^{-At}x$，故稳态二点相关为 $\ell^{\mathsf T}e^{-At}\mathbb E[X_0X_0^{\mathsf T}]\ell=\ell^{\mathsf T}e^{-At}\Sigma\ell$。在时间平方区域上，相隔 $t\in[0,T]$ 的配对长度为 $T-t$，由于标量相关偶对称需乘二，从而得到 (30.1)。指数衰减可作支配，积分极限为 $2\ell^{\mathsf T}A^{-1}\Sigma\ell$，其中 $\int_0^\infty e^{-At}dt=A^{-1}$ 由直接积分 $(e^{-At})'=-Ae^{-At}$ 得到。最后 $A^{-1}=\Sigma(D+Q)^{-1}$，便是 (30.2)。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解。** 此时 $S=Q$，$-S^2=\operatorname{diag}(q^2,q^2,0)$。用 (30.3) 得
$$
 \sigma_Q^2((1,2,3)^{\mathsf T})=2\left(\frac5{1+q^2}+9\right).
$$
只读第三坐标时 $\ell=(0,0,1)^{\mathsf T}$，方差恒为 $2$。第一种读数的极限为 $18$，因为其第三分量的系数为 $3$，贡献是 $3^2$ 乘只读第三坐标时的系数。旋转无法改动自己的轴向零空间。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解。** 漂移本征值为 $2\pm\sqrt{1-q^2}$。最慢指数在 $|q|=1$ 第一次达到最大值 $2$。取 $\ell=(1,0)$，方差系数为 $6/(3+q^2)=3/2$，而 $q=0$ 时为 $2$。于是这一旋转强度的时间平均方差系数降低了四分之一，还没有减到一半。超过这个 $|q|$ 后仍可降低平均方差，但最慢本征指数已经不变。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解。** 方差比与方向无关，为 $d_1d_2/(d_1d_2+q^2)$，要小于或等于 $1/2$，当且仅当 $q^2\ge d_1d_2$。熵产生随着 $q^2$ 增加，因此最小熵产生率恰为
$$
 d_1d_2(1/d_1+1/d_2)=d_1+d_2 ,
$$
由 $|q|=\sqrt{d_1d_2}$ 取得。这里基线的熵产生率为零，所以所需增加量等于这个值。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解。** 对 $D=\delta I$，$X_t\mid X_0=x$ 的均值为 $e^{-\delta t}e^{-Qt}x$，协方差为 $(1-e^{-2\delta t})I$。均值平方的模不受 $e^{-Qt}$ 影响，所以
$$
 \mathbb E[|X_t|^2-d\mid X_0=x]=e^{-2\delta t}(|x|^2-d).
$$
与 $f(X_0)$ 相乘取期望，得到 $2d\,e^{-2\delta t}$。当 $\delta=1$ 时是章内公式；一般情况下，积分给渐近方差系数 $2\int_0^\infty2d\,e^{-2\delta t}dt=2d/\delta$，仍不依赖 $Q$。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**31.1　解。** 记 $P=C^{-1}$，则 $AC=T\mathsf I+Q$、$A^\top=P(T\mathsf I-Q)$，所以
$$
 ACA^\top-TA=-(T\mathsf I+Q)PQ=-TPQ-QPQ.
$$
由 $P^\top=P,Q^\top=-Q$ 得 $\operatorname{tr}(PQ)=-\operatorname{tr}(QP)=-\operatorname{tr}(PQ)$，故第一项的迹为零。第二项等于 $QPQ^\top$，取迹就是所求。$(PQ)_{ii}=\sum_jP_{ij}Q_{ji}$ 本身一般不为零，只有不同 $i$ 的贡献合起来相消。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**31.2　解。** $R_v=-i\omega/(a-i\omega)=(\omega^2-ia\omega)/(a^2+\omega^2)$，而 $S_v=2T\omega^2/(a^2+\omega^2)$。它正好等于 $2T\Re R_v$，故 $\Delta_1$ 为零，且 $C=T/a$ 使 $J_1=a^2(T/a)-Ta=0$。单独积分 $S_v$ 等于积分一个在无穷远趋近 $2T$ 的正函数，必发散；温度仍可由平衡方差 $T/a$ 或谱的高频极限估计，但速度谱的积分不代表有限的点态速度方差或耗散功率。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**31.3　解。** 设斜对称单位生成元为 $L$，则 $A+A^\top=2a\mathsf I$。所以 $C=(T/a)\mathsf I$ 解 Lyapunov 方程，且由稳定性解唯一。$AA^\top=(a^2+b^2)\mathsf I$，代入 (31.3) 给
$$
 J_1=J_2=(T/a)(a^2+b^2)-Ta=Tb^2/a,\qquad
 J/T=2b^2/a .
$$
无论 $b$ 如何，平稳方差和温度都相同；$b$ 从零变为非零才产生可见的热率和熵产。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**31.4　解。** 对 $|\omega|$ 大于任一固定的 $\|A\|$，展开发现 $G=i\mathsf I/\omega+O(\omega^{-2})$，于是 $AGG^\dagger A^\top=O(\omega^{-2})$。$iA/\omega$ 的对角元纯虚，$\Re(AG)_{ii}$ 同样是 $O(\omega^{-2})$。两段遗漏尾部的绝对积分至多为常数乘 $2\int_B^\infty\omega^{-2}d\omega=2/B$。它只给出误差大小，不给出误差符号：如果有负尾部，那么截断甚至可以从上方趋近全值。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**31.5　解。** 对足够光滑且有紧支撑的 $h$，端点求导给 $h(t)$，核的导数给 $-\int_{-\infty}^t Ae^{-A(t-s)}h(s)\,ds$。因此速度响应核为
$$
 \delta_0(t)\mathsf I-\mathbf 1_{t>0}Ae^{-At},
$$
其 Fourier 变换为 (31.4)，第一项就是常数 $\mathsf I$。若漏掉该项，错读的响应当 $|\omega|\to\infty$ 趋向零，而速度谱的对角趋向 $2T$，因此错读后的差额仍有常数底，不可积。它不能与真实热率相等。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**32.1　解。** $A$ 正规，复域下可幺正对角化，因而 (32.2) 第一项为零。本征值为 $a\pm ib$，用 (32.3) 得
$$
 \Delta_{\rm tot}(\omega)
 =\frac{8T\omega^2b^2}{[a^2+(\omega-b)^2][a^2+(\omega+b)^2]} .
$$
若 $b\ne0$ 且 $\omega\ne0$，分子严格为正。两个模虽不经上三角项耦合，成对频移仍让同一频率的两种读数有净差额。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**32.2　解。** 当 $a\ne c$，
$$
 \frac{\omega^2}{(a^2+\omega^2)(c^2+\omega^2)}
 =\frac{1}{c^2-a^2}
    \left(\frac{c^2}{c^2+\omega^2}-\frac{a^2}{a^2+\omega^2}\right).
$$
利用 $\int_{\mathbb R}(\omega^2+s^2)^{-1}d\omega/(2\pi)=1/(2s)$ 得积分 $1/[2(a+c)]$。取 $c\to a$，在 $a/2\le c\le 2a$ 的小邻域上，被积函数可统一由 $\omega^2/[(a^2+\omega^2)(a^2/4+\omega^2)]$ 支配，故等重时积分为 $1/(4a)$。乘上 $2Tb^2$ 得 $J=Tb^2/(a+c)$。本征多项式 $(z-a)(z-c)$ 只读对角元，但是矩阵传递函数还读到非对角元，额外的平方项正来自这里。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**32.3　解。** 将 $Q$ 和 $C^{-1}$ 代进 $-(\mathsf I+Q)C^{-1}Q$，得对角 $(-1/8,3/8)$。频域式 (31.7) 则给
$$
 \lim_{|\omega|\to\infty}\omega^2\Delta_1(\omega)
  =2\bigl[(AA^\top)_{11}-(A^2)_{11}\bigr]
  =2\bigl[(49/16+1/4)-(49/16+3/4)\bigr]=-1 .
$$
所以任意充分大的 $|\omega|$ 下都严格为负。相反，迹仍为正，因为 $A_{12}\ne A_{21}$，符合定理 32.1 的判据。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**32.4　解。** 按 $G=i\omega^{-1}(\mathsf I+iA/\omega)^{-1}$ 展开，
$G=i\mathsf I/\omega+A/\omega^2-iA^2/\omega^3+O(\omega^{-4})$。式 (31.7) 的实对角差首项给
$$
 \Delta_{\rm tot}=\frac{2T}{\omega^2}\operatorname{tr}(AA^\top-A^2)+O(\omega^{-4}).
$$
这些实对角项是 $1/\omega$ 的实解析偶函数（实 $A$ 使 $G(-\omega)=\overline{G(\omega)}$），故没有奇次项。再展开 Frobenius 范数：
$\|A-A^\top\|_F^2=2\operatorname{tr}(AA^\top)-2\operatorname{tr}(A^2)$。偶谱两端各积分一次，给 $T\|A-A^\top\|_F^2/(\pi B)+O(B^{-3})$，而由逐频非负性，$J(B)$ 随 $B$ 单调不减。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**32.5　解。** 取固定 $\alpha>0$，隐藏块用 $\alpha\mathsf I+b\begin{pmatrix}0&-1\\1&0\end{pmatrix}$，并以独立的二维 Brown 噪声、同一温度 $T$ 驱动。完整漂移阵为该块与标量 $a$ 的直和，实部均为正。第一坐标对初始稳态、噪声路径和自身外力均由独立标量方程决定，完全不读 $b$。由题 31.3，隐藏块耗散为 $2Tb^2/\alpha$，而第一坐标耗散为零。给定所需总热率 $j\ge0$，取 $b=\sqrt{\alpha j/(2T)}$，所以连同零值在内，每个非负值都可以实现。

</div>
<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**33.1　解。** 行生成元为 $\begin{pmatrix}-3&2&1\\1&-4&3\\4&2&-6\end{pmatrix}$，求行列式得 $D_0(s)=s^3+13s^2+42s$。$U=24,W=2$，故 $J=22/42=11/21$，$V=[26-26(11/21)^2]/42=4160/9261$。独立解 $\pi Q_0=0,\ \sum_i\pi_i=1$ 得 $\pi=(3/7,1/3,5/21)$。第一条边的净流为 $2(3/7)-1(1/3)=11/21$。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**33.2　解。** 各行和都为 $u(e^{\theta/N}-1)+w(e^{-\theta/N}-1)$，故 $\mathbf1$ 是严格正的右本征向量，这个值就是 $\mu(\theta)$。求导得 $J=(u-w)/N,\ V=(u+w)/N^2$，且 $V/|J|=(u+w)/(N|u-w|)=\coth(|\mathcal A|/(2N))/N$。原尺度的跳步为 $\pm1$，换成绕圈计数每步除 $N$；均值随尺度一次、方差随尺度二次，所以并非都除以 $N$。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**33.3　解。** 记截口倾斜矩阵为 $Q_\theta^{\mathrm{cut}}$。设对角矩阵 $G_{ii}=e^{\theta i/N}$，则 $G^{-1}Q_\theta^{\mathrm{cut}}G$ 的非截口顺、逆因子为 $e^{\pm\theta/N}$。在 $N-1\to0$ 截口，多出来的 $e^\theta$ 乘 $e^{-\theta(N-1)/N}$ 仍为 $e^{\theta/N}$；反向同理。对角项不变，所以恰为 (33.1)，谱一致。轨道上这是把计数加上首尾状态差除 $N$。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**33.4　解。** 详细平衡意味着 $\pi_{i+1}/\pi_i=u_i/w_{i+1}$，沿整圈连乘必有 $U=W$。反过来从 $\pi_0$ 的任意正值按该递推定义，乘积等于一保证最后一步回到同一值，归一化即可。例 $u=(2,3,4)$、$w=(1,4,6)$ 给两乘积都是 $24$，不变分布为 $(4,2,1)/7$。正、逆的平均绕行抵消却不等于每条轨道都没有位移；代入 (33.3)，$V=48/D_0'(0)>0$。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**33.5　解。** 新无倾斜矩阵是 $cQ_0$，故新多项式为 $c^N D_0(s/c)$；新 $U,W$ 各乘 $c^N$，亲和 $\mathcal A$ 不变。$D_0'(0)$ 乘 $c^{N-1}$，$D_0''(0)$ 乘 $c^{N-2}$，所以两式 (33.3) 分别给新 $J=cJ$、新 $V=cV$，非零流的归一化噪声 $V/|J|$ 不变。平衡时比值仍未定义。时间重标下，新过程在时刻 $t$ 的分布就是旧过程在 $ct$ 的分布，故单位时间的漂移和方差也都乘 $c$。

</div>

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**34.1　解。** $D_0(s)=s^3+13s^2+42s$ 且 $U=24,W=2$，所以 $\widehat F(s)=26/(s^3+13s^2+42s+26)$，$p_+=12/13$。$m=42/26=21/13$，$s_\tau^2=(21/13)^2-26/26=272/169$。又 $\delta=11/13$，代入 (34.3) 得 $V=[(1-121/169)+(121/169)(272/441)]/(21/13)=4160/9261$；这和特征值的二次导数给的结果相同。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**34.2　解。** $\tau$ 为三个独立指数等待之和，均值 $m=2a+b$，方差 $2a^2+b^2$。单向情况下 $V/J=(2a^2+b^2)/(2a+b)^2$。以三分之一作基准并通分得 $V/J=1/3+2(a-b)^2/(3m^2)$，故均匀等待 $a=b$ 时最小；若 $b$ 明显长于 $a$，把两快步当成更多独立时间分段也压不掉慢步对总波动的主导。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**34.3　解。** 内点有 $(s+2k)g(x)=k[g(x-1)+g(x+1)]$。$s>0$ 时令 $\gamma=\operatorname{arcosh}(1+s/(2k))$，由两端条件或对称性得 $g(x)=\cosh(\gamma x)/\cosh(\gamma N)$。唯一性也可由最大值原理得到：边界为零的齐次差在正内最大点不满足 $s>0$ 的方程。故 $g(0)=1/\cosh(\gamma N)$；$s=0$ 用连续性为一。$\gamma^2=s/k+O(s^2)$，故 $g(0)=1-N^2s/(2k)+O(s^2)$，取负导数得到所求均值。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**34.4　解。** 右先到概率 $p(x)$ 满足离散调和式 $2p(x)=p(x-1)+p(x+1)$，边界 $p(-N)=0,p(N)=1$，故 $p(1)=(N+1)/(2N)$。从 $1$ 到 $N$ 至少 $N-1$ 步，而到 $-N$ 至少 $N+1$ 步。总跳数由速率 $2k$ 的 Poisson 时钟产生。恰走最短的全顺路径在时间 $t$ 内给右向概率首项 $(kt)^{N-1}/(N-1)!$，超过最少步的其他贡献为 $O(t^N)$。左向概率至多 $O(t^{N+1})$。即使分别除以固定非零的方向概率，两条件时间分布在零附近的阶也不同，故不独立。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**34.5　解。** 对每个 $s>0$ 和 (34.2) 的两根，停止时的指数因子变成 $z_\pm^{m_0}$ 或 $z_\pm^{-m_0}$。两本征向量值仍在同一个起点相位。与 (34.1) 相同的二元线性方程给 $F_+^{(m_0)}(s)=1/(z_+^{m_0}+z_-^{m_0})$，$F_-^{(m_0)}(s)=(z_+z_-)^{m_0}/(z_+^{m_0}+z_-^{m_0})$；两者比例等于 $(U/W)^{m_0}$，与 $s$ 无关。取 $s\downarrow0$ 给方向赔率，除以方向概率再用变换唯一性即得独立。若两端用不同圈数，线性方程中不再是同一正变量与它的倒数；解的比例一般含两根的和或差随 $s$ 的变化，不能消成固定乘积的幂。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

按 Leibniz 公式，
$$
 q_+'(x)=\Phi'(x)q_+(x)+e^{\Phi(x)}
 [e^{-\Phi(x+L)}-e^{-\Phi(x)}]
 =\frac{b(x)}Dq_+(x)-(1-e^{-\mathcal A}).
$$
因此 $bp_{\mathrm s}-Dp_{\mathrm s}'=D(1-e^{-\mathcal A})/Z$，与位置无关。由 (35.4) 可知 $q_+$ 连续、严格正且周期，故在紧区间 $[0,L]$ 上取得最小值，且最小值非零。这保证 $1/p_{\mathrm s}$ 在整个周期有界，使正文的熵产积分有限。这里不要求势有任何特殊对称性。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

因为 $b=-DU'$，
$$
 \Phi(x)=-U(x)+U(0)=a[1-\cos(2\pi x/L)].
$$
它为周期函数，故 $\mathcal A=0$。由 (35.6) 去掉共同因子 $e^a$ 后有
$$
 p_{\mathrm s}(x)=
 \frac{e^{-a\cos(2\pi x/L)}}{\int_0^L e^{-a\cos(2\pi y/L)}dy},
 \qquad J_{\mathrm s}=0,\qquad \sigma=0.
$$
当 $a\ne0$，不同位置的势能不同，所以平衡概率非均匀。但 $p_{\mathrm s}'=(b/D)p_{\mathrm s}$，漂移造成的概率流恰与扩散造成的反向概率流抵消。非均匀的平衡分布不等同于非零的定常净流。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

把漂移和扩散同时改为 $cb,cD$ 后，比值 $b/D$ 不变，所以 $\Phi,\mathcal A,q_+,Z,p_{\mathrm s}$ 都不变。式 (35.5) 给新流 $J_{\mathrm s}^{\mathrm{new}}=c J_{\mathrm s}$，平均速度 $v=LJ_{\mathrm s}$ 同样乘 $c$，式 (35.9) 给新熵产 $\sigma^{\mathrm{new}}=c\sigma$。这相当于把原过程的时间尺度加快 $c$ 倍，改变的是过程的速率而不是其定常概率。若仅改变漂移而保持 $D$，则一般会改变 $b/D$，进而连定常密度和沿周期的驱动积分都改变，不能作同样的时间重标解释。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

若 $J_{\mathrm s}=0$，由定常流方程 $bp-Dp'=0$ 且 $p>0$，可除以 $Dp$ 得 $b/D=p'/p=(\log p)'$。对一个周期积分，周期函数 $\log p$ 在两端相同，故 $\mathcal A=0$。反之若 $\mathcal A=0$，取 $U(x)=-\Phi(x)$，它因 (35.3) 是周期函数，且 $-DU'=D\Phi'=b$。因此 $p=e^{-U}/\int_0^L e^{-U}$ 是正归一化定常密度，代入流方程得 $J_{\mathrm s}=0$。该分布也由定理 35.1 的唯一性确定。两方向同时说明了零净流与存在一个周期势的等价性。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

由 (35.7)、(35.8) 和 $\int p_{\mathrm s}=1$，
$$
 \sigma=\frac{v^2}{DL^2}\int_0^L\frac{dx}{p_{\mathrm s}(x)}
 \ge\frac{v^2}D ,
$$
其中使用 Cauchy–Schwarz 得到 $\int p_{\mathrm s}^{-1}\ge L^2$。取 $b(x)\equiv v$，定常密度均匀，净流 $v/L$，因此满足给定平均速度并恰有 $\sigma=v^2/D$。若 $p_{\mathrm s}$ 非均匀，Cauchy–Schwarz 等号条件失效，且 $v\ne0$ 保证前因子正，所以 $\sigma$ 严格大于 $v^2/D$。若 $v=0$，这种严格性不成立，不同非均匀平衡也可以都具有零熵产。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

设 $q_-=e^{-\Phi(x)}I(x)$，$I(x)=\int_{x-L}^x e^{\Phi(y)}dy$。则
$$
 \begin{aligned}
 q_-'&=-\Phi' q_-+
 e^{-\Phi(x)}[e^{\Phi(x)}-e^{\Phi(x-L)}]\\
 &=-\frac bD q_-+(1-e^{-\mathcal A}).
 \end{aligned}
$$
另一方面写成双重积分
$$
 \int_0^L q_-(x)\,dx=
 \int_0^L\int_0^L e^{\Phi(x-s)-\Phi(x)}\,ds\,dx .
$$
固定 $s$ 后，令 $z=x-s$，内层关于位置的积分变为在 $[-s,L-s]$ 上积分 $e^{\Phi(z)-\Phi(z+s)}$。这是 $L$ 周期函数，故与在 $[0,L]$ 上积分相同。再积分 $s$ 就是 $Z=\int_0^L q_+\,dx$。因此 $g=Lq_-/Z$ 的积分恰为 $L$，$\int_0^L(g-1)dx=0$，所以 $g-1$ 是某个周期函数 $\chi$ 的导数。这正是 (36.1) 的修正子构造所需条件。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

对 $b_0\ne0$，$\Phi(x)=b_0x/D$，$\mathcal A=b_0L/D$。分别计算两个定长区间积分得
$$
 q_+=q_-=\frac{D}{b_0}(1-e^{-b_0L/D})=:q_*.
$$
此值严格正。故 $Z=Lq_*$，$p_{\mathrm s}=1/L,\ g=1$，而由 (36.6) 有效扩散为 $D$。对 $b_0=0$，两个积分直接为 $L$、$Z=L^2$，结论相同。另一方面显式过程 $X_t-X_0=b_0t+\sqrt{2D}W_t$ 的方差直接为 $2Dt$，恰核对有效扩散公式。相位空间均匀与常漂移不矛盾，漂移只改动位移的平均值。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

在平衡公式中 $\Phi_0=af$ 的共同常数不影响 $Z_+Z_-$。由于 $f$ 在有限区间有界且平均零，Taylor 展开与积分可交换，得
$$
 Z_\pm=L+\frac{a^2}{2}\int_0^L f(x)^2dx+O(a^3).
$$
而 $Z_+(a)Z_-(a)$ 关于 $a$ 为偶的解析函数，故三次项必消失，乘积为
$$
 Z_+Z_-=L^2\left[1+a^2\left(\frac1L\int_0^L f^2dx\right)+O(a^4)\right].
$$
由 (36.7) 取倒数即得
$$
 D_{\mathrm{eff}}/D=1-a^2\frac1L\int_0^L f^2dx+O(a^4).
$$
在正弦势的例子中 $f$ 可取 $\cos(2\pi x/L)$ 或其负值，其平均平方都为 $1/2$，所以得到 $1-a^2/2+O(a^4)$，与例 36.3 一致。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

这时 $\mathcal A=FL/D$ 且 $J_{\mathrm s}=v(F)/L$。由 (35.9) 得 $\sigma(F)=F v(F)/D$。式 (36.8) 是在零点附近的光滑函数，$v(0)=0$；利用 (36.9)，
$$
 v(F)=\frac{D_{\mathrm{eff}}(0)}{D}F+O(F^2).
$$
所以
$$
 \sigma(F)=\frac{D_{\mathrm{eff}}(0)}{D^2}F^2+O(F^3).
$$
这里 $F$ 具有附加漂移速度的单位，不是直接的物理力。二阶系数正，因为 $D_{\mathrm{eff}}(0)>0$。一阶项消失是因为无驱动参考状态既没有总驱动也没有定常净流，二者各自的一阶量相乘才是熵产。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

漂移与扩散均乘以 $c$ 以后，$\Phi$ 由比值 $b/D$ 决定而不变，$\mathcal A,q_\pm,Z,p_{\mathrm s}$ 及修正子导数 $g$ 均不变。于是 (36.6) 中唯一改变的前因子是 $D$，给 $D_{\mathrm{eff}}^{\mathrm{new}}=cD_{\mathrm{eff}}$。平衡点若将附加漂移也按同样的时间重标记为 $F'=cF$，则新的平均速度关系为 $v_{\mathrm{new}}(F')=c v(F'/c)$，对 $F'$ 在零点求导正好仍为 $v'(0)$。该无量纲响应就是 $D_{\mathrm{eff}}/D$，分子分母同时乘 $c$，只依赖相对空间漂移结构，不依赖选定的微观时间速率单位。

</div>


## 第37章　周期扩散的有效方差之外，整条长时间轨迹是否也趋于 Brownian 运动

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

常漂移下 $\Phi(x)=b_0x/D$，$\mathcal A=b_0L/D\ne0$，由 (37.2) 给
$$
 C=\frac{\int_0^L e^{b_0y/D}h(y)dy}{D(e^{b_0L/D}-1)} .
$$
该值使 $w(L)=w(0)$，所以解周期。积分方程 $Dw'+b_0w=h$ 于一整周期，导数积分为零，故 $b_0\int w=\int h=0$，由于 $b_0\ne0$，得到 $\int w=0$。这里常漂移的定常密度为 $1/L$，故中心化确等于普通平均零。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

此时 $\mathcal L=D\partial_x^2$，取 $\zeta(x)=-D^{-1}\cos x$，则 $D\zeta''=\cos x$ 且周期均值零。其函数范数与导数范数都是 $D^{-1}$。代入 (37.4) 得
$$
 \mathbb E\sup_{u\in[0,1]}
   \left|\frac1T\int_0^{Tu}\cos X_s\,ds\right|^2
 \le\frac{8}{D^2T^2}+\frac{16}{DT}.
$$
这只是统一上界，不是主修正子的精确有限时方差。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

由 (37.6)，$\mathbb E M_t=0$（被积函数有界），因而 $\mathbb E(X_t-X_0)-vt=-\mathbb E[\chi(X_t)-\chi(X_0)]$，绝对值至多 $2\|\chi\|_\infty$。由 (37.7) 在 $u=1$ 的均方估计，$\mathbb E\langle M\rangle_t=2D_*t+O(\sqrt t+1)$，即 $\mathbb EM_t^2$ 同样。正确子差的平方期望有界，鞅与该差的交叉项绝对值由 Cauchy 为 $O(\sqrt t+1)$，所以中心化于 $vt$ 的平方期望为 $2D_*t+O(\sqrt t+1)$。再减去均值与 $vt$ 的差的平方（有界），得方差除以 $2t$ 的极限为 $D_*$。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

常漂移时 $v=b_0$，由 (36.2) 可取 $g=1$（满足周期及平均条件），于是 $\chi'=g-1=0$，选 $\chi=0$。鞅为 $M_t=\sqrt{2D}W_t$，二次变差正好为 $2Dt$，因此 $D_*=D$。此时 $Z_T(u)=\sqrt{2D}W_{Tu}/\sqrt T$，由 Brownian 缩放性对每个 $T>0$ 即具有 $\sqrt{2D}B_u$ 的路径分布，不仅是极限。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

在连续路径空间中取值和相减都是连续映射，所以由 (37.8)，固定 $u$ 的 $Z_T(u)$ 趋 $N(0,2D_*u)$。两个增量 $Z_T(u_2)-Z_T(u_1)$、$Z_T(u_4)-Z_T(u_3)$ 联合趋于两个独立的中心正态，其方差分别为 $2D_*(u_2-u_1)$、$2D_*(u_4-u_3)$，由 Brownian 不相交时间段增量独立而来，联合极限的协方差为零。本结论是极限分布的独立性，不断言原周期过程在所有有限时间内这些增量已独立。

</div>

## 第38章　处于平衡的周期扩散，其有限观测时间的位移方差为什么逐渐降低

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

周期分部积分给
$$
 \int f(Dg''+bg')p
 =-D\int f'g'p+\int f g'(bp-Dp')=-D\int f'g'p,
$$
因为平衡时 $bp=Dp'$。又取普通周期平均 $\bar f$，有 $\operatorname{Var}_p f\le p_{\max}\int(f-\bar f)^2\le (p_{\max}/p_{\min})(L/2\pi)^2\int f'^2p$。在中心化半群像上对平方范数求导，得到导数至多 $-2D(p_{\min}/p_{\max})(2\pi/L)^2\|P_t f\|_p^2$。这给范数的衰减指数 $\rho=D(p_{\min}/p_{\max})(2\pi/L)^2$。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

对固定 $s$，反向方程使 $P_{s-r}b(X_r)$ 为鞅，得
$b(X_s)=P_s b(X_0)+\sqrt{2D}\int_0^s(P_{s-r}b)'(X_r)dW_r$。
与 $W_t$ 取期望，初始项为零，随机积分项由交叉 Itô 等距变为 $\sqrt{2D}\int_0^s\mathbb E(P_{s-r}b)'(X_r)dr$。在这里使用初始相位定常，期望替换为 $\int p(P_{s-r}b)'$；再由周期分部积分及零流平衡的 $p'=bp/D$，它等于 $-C(s-r)/D$，换元即得 $-\sqrt{2/D}\int_0^s C(r)dr$。缺少定常性或零流关系，都不能未经修改得到该式。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

若 $b\ne0$，由 (38.2) 的半群表示，$C(r)>0$ 对所有有限 $r$。于是 (38.7) 中的积分对任意 $t>0$ 严格正，故 $D_t$ 严格递减。由于 $C(r)=C(0)+o(1)$ 在 $r\downarrow0$ 时成立，
$$
 D_t=D-C(0)\int_0^t(1-r/t)dr+o(t)
    =D-\frac{t}{2}\|b\|_p^2+o(t).
$$
因此非平凡漂移的初始斜率为负；此处 $D_t$ 不是无量纲归一化过程的方差本身，而是方差除以两倍观测时间。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

直接积分，
$$
 \int_0^t(1-r/t)c e^{-\omega r}dr=
      \frac c\omega-\frac{c}{\omega^2 t}(1-e^{-\omega t}).
$$
故 $D_t=D-c/\omega+c(1-e^{-\omega t})/(\omega^2t)$，长时间形式为 $D-c/\omega+c/(\omega^2t)+O(e^{-\omega t}/t)$。这里的 $1/t$ 系数 $c/\omega^2$ 恰等于 $\int_0^\infty r C(r)dr$。若任意给定的 $c,\omega,D$ 使 $D-c/\omega<0$，该关联函数不能满足本周期扩散模型的真实关系；本题仅检验积分恒等式的代数计算，不宣称这些任意参数都对应物理扩散。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

平衡正确子由 $\mathcal L\chi=-b$ 仅确定至常数，而 (38.9) 的 $\chi=\int_0^\infty P_r b\,dr$ 具有零 $p$-平均。若用 $\widetilde\chi=\chi+c$，其平方范数为 $\|\chi\|_p^2+c^2$（因为 $\int p=1,\int\chi p=0$），不应让这一任意常数进入观测方差。正确系数为
$$
 \operatorname{Var}_p(\widetilde\chi)
 =\int(\widetilde\chi-\int\widetilde\chi p)^2p=\|\chi\|_p^2 .
$$
若 $b=0$，周期 $\mathcal L\widetilde\chi=0$ 的解为常数，故方差为零，与自由扩散没有 $1/t$ 修正一致。

</div>


## 第三十九章习题解答

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

由 (39.2)，对 $kh\le t<(k+1)h$ 有 $\mathbb P(\tau>t)\le(1-\varepsilon_h)^k$。对 $\theta>0$，非负积分交换给
$$
 \mathbb Ee^{\theta\tau}
 =1+\theta\int_0^\infty e^{\theta t}\mathbb P(\tau>t)dt
 \le1+\sum_{k\ge0}(1-\varepsilon_h)^k
                       (e^{\theta(k+1)h}-e^{\theta kh}).
$$
右侧为公比 $(1-\varepsilon_h)e^{\theta h}$ 的几何级数加一，所以当 $0<\theta<-\log(1-\varepsilon_h)/h$ 时有限。若固定步长退出概率恰为一则尾部直接截断，无需该限制；通常这里 $0<\varepsilon_h<1$。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

常系数矩阵 $B_s$ 的特征方程为 $r^2+(B_0/D)r-s/D=0$，根
$$
 r_\pm=\frac{-B_0\pm\sqrt{B_0^2+4Ds}}{2D}.
$$
传递矩阵为 $M_s=e^{LB_s}$，其迹为 $e^{Lr_+}+e^{Lr_-}$（重复根时亦成立），即
$$
 2e^{-\mathcal A/2}\cosh\!\left(\frac L{2D}\sqrt{B_0^2+4Ds}\right),
 \qquad \mathcal A=B_0L/D .
$$
因此 (39.6) 给
$$
 \mathbb Ee^{-s\tau}
 =\frac{\cosh(\mathcal A/2)}
        {\cosh(L\sqrt{B_0^2+4Ds}/(2D))}.
$$
在 $s=0$ 时分子分母相等，核对完毕。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

常漂移为零时，由第39.2题得 $\mathbb Ee^{-s\tau}=1/\cosh(L\sqrt{s/D})$。用 $\cosh x=1+x^2/2+x^4/24+O(x^6)$ 展开倒数，
$$
 \mathbb Ee^{-s\tau}=1-\frac{L^2}{2D}s+
                    \frac{5L^4}{24D^2}s^2+O(s^3).
$$
有有限正指数矩保证可逐阶识别矩，故 $\mathbb E\tau=L^2/(2D)$、$\mathbb E\tau^2=5L^4/(12D^2)$，方差为 $5L^4/(12D^2)-L^4/(4D^2)=L^4/(6D^2)$。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

由于 $J$ 为 $\pm1$，由 (39.7)
$$
 \mathbb EJ=p_+-p_-=\frac{1-e^{-\mathcal A}}{1+e^{-\mathcal A}}
                  =\tanh(\mathcal A/2),\qquad
 \operatorname{Var}J=1-(\mathbb EJ)^2
                  =\frac{4e^{-\mathcal A}}{(1+e^{-\mathcal A})^2}.
$$
(39.8) 给两方向下 $\tau$ 的条件法完全相同且等于无条件法；由所有矩有限可得相同的条件均值与方差，这不只是首个矩相同的结论。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

记 $I=I(x),I_L=I(L)$，由
$$
 F_0(x)^{-1}=\begin{pmatrix}1&-I e^\Phi\\0&e^\Phi\end{pmatrix}
$$
得
$$
 F_0(x)^{-1}\begin{pmatrix}0&0\\1/D&0\end{pmatrix}F_0(x)
 =\frac{e^\Phi}D\begin{pmatrix}-I&-I^2\\1&I\end{pmatrix}.
$$
左乘 $M_0=\begin{pmatrix}1&I_L\\0&e^{-\mathcal A}\end{pmatrix}$ 后的迹为
$e^\Phi[I_L-I+e^{-\mathcal A}I]/D$。分割周期积分即 $e^\Phi\int_x^{x+L}e^{-\Phi(y)}dy/D$，所以迹微分为 $Z/D$。当 $\mathcal A=0$，$\operatorname{tr}M_0=2$，直接对 $\mathbb Ee^{-s\tau}=2/\operatorname{tr}M_s$ 求右导数得到 $\mathbb E\tau=Z/(2D)$，没有使用除以 $1-e^{-\mathcal A}$ 的步骤。

</div>

## 第四十章习题解答

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

在每个有限停时 $T_n$ 后，强 Markov 性使未来过程的条件法只依赖当前状态。完成定义保证 $X_{T_n}=x_0+L\sum_{i\le n}J_i$，而漂移是 $L$ 周期，所以平移至当前起点后，方程及下一完成区间与初次完全相同。故下一对 $(\tau_{n+1},J_{n+1})$ 的条件联合概率法与历史无关且等于初次概率法，归纳得独立同分布。如果完成距离不是周期整数倍，完成后一般移动到不同的圆周相位，漂移的平移不再与原漂移一致，下一段条件分布可能依赖以往完成方向，故不能直接得到同分布。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

$b=0$ 时 $\mathcal A=0$，所以 $j=0$、$s_J^2=1$。第39.3题得到 $\mathfrak m=L^2/(2D)$、$s_\tau^2=L^4/(6D^2)$。故
$$
 v=Lj/\mathfrak m=0,\qquad
 D_{\rm eff}=\frac{L^2}{2\mathfrak m}
          \left[1+0\cdot s_\tau^2/\mathfrak m^2\right]=D .
$$
原模型本就是扩散系数 $D$ 的 Brownian 运动，这核对了更新公式。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

$j=2p_+-1=1/2$，$s_J^2=1-j^2=3/4$。由 (40.4) 和 (40.7) 的代数表达，
$$
 v=\frac{1/2}{3}=\frac16,\qquad
 D_{\rm eff}=\frac1{6}\left(\frac34+
                         \frac{(1/4)\cdot2}{9}\right)
           =\frac{29}{216}.
$$
这里的计算只是假定独立更新的时间和方向具有题给矩；是否真能由某个周期漂移同时实现这些矩，需要另外验证，不由该代数自动推出。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

$N_t=4$ 时 $W_t=2$ 表示三正一负，概率 $4p_+^3p_-$；$W_t=-2$ 表示一正三负，概率 $4p_+p_-^3$。比值是 $(p_+/p_-)^2=e^{2\mathcal A}$，与 (40.8) 一致。$N_t=3$ 时三个 $\pm1$ 的和为奇数，可能的值仅 $-3,-1,1,3$，所以两个事件均不可能；应以乘法等式 $0=e^{2\mathcal A}\cdot0$ 理解对称式而不是做零除法。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

$n\ge1$ 时，
$$
 \mathbb P(N_t\ge n)=\mathbb P(T_n\le t)
 =\mathbb P(e^{-sT_n}\ge e^{-st})\le e^{st}(\mathbb Ee^{-s\tau})^n .
$$
因为 $\tau>0$ 几乎必然，Laplace 变换随 $s\to\infty$ 趋零。选 $s$ 使 $e^\theta \mathbb Ee^{-s\tau}<1$，将尾界代入 $e^{\theta N}$ 的尾和展开（或直接对 $\mathbb P(N_t=n)$ 用上界）即可得指数矩有限。因为 $|W_t|\le N_t$，任意实指数也有限。于是 (40.8) 乘 $e^{kLm}$ 并对整数求和合法：
$$
 \mathbb E e^{kL W_t}
 =\sum_m e^{(kL+\mathcal A)m}\Pr(W_t=-m)
 =\mathbb E e^{(-kL-\mathcal A)W_t}.
$$
此即 (40.9)。

</div>


## 第四十一章习题解答

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

常漂移时 $r_k\equiv1$ 是正周期本征函数，因为 $\mathcal L_k1=Dk^2+B_0k$。由正分支唯一性，$\lambda(k)=Dk^2+B_0k$。$\mathcal A=B_0 L/D$，于是
$$
 \lambda(-B_0/D-k)
 =D(-B_0/D-k)^2+B_0(-B_0/D-k)=Dk^2+B_0k.
$$
确实满足 (41.8)。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

$\mathcal A=0$ 时 $p_+=p_-=1/2$、$q(k)=\cosh(kL)\ge1$，等号恰 $k=0$。根方程给 $\mathbb E e^{-\lambda(k)\tau}=1/q(k)\le1$。因 $\tau>0$ 几乎必然，该变换在零取一、对负参数（若有限）严格大于一，故 $\lambda(k)\ge0$。当 $k\ne0$ 时右端严格小于一，因此 $\lambda(k)>0$。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

令 $z=e^{kL}>0$，$q(k)-1=p_+z+p_-/z-1$，乘 $z$ 得 $p_+z^2-z+p_-=p_+(z-1)(z-p_-/p_+)$。两个正根为 $z=1,e^{-\mathcal A}$，对应不同的实参数 $k=0,-\mathcal A/L$。两根之间二次式负，之外正。由 (41.7)，$q=1$ 时根为零；$q<1$ 时变换值大于一，必有 $\lambda<0$；$q>1$ 时变换值小于一，必有 $\lambda>0$。由于所有实参数的根存在且有限，不需要额外假设负参数 Laplace 变换必然存在。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

常漂移的迹公式为 $2e^{-\mathcal A/2}\cosh(L\sqrt{B_0^2+4Ds}/(2D))$。令 $s=Dk^2+B_0k$，根号成为 $|B_0+2Dk|$。由 $\cosh$ 偶性，迹为
$$
 2e^{-\mathcal A/2}\cosh(kL+\mathcal A/2)
       =e^{kL}+e^{-\mathcal A-kL},
$$
即 (41.9)。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

展开 $\mathcal L_k(r_ku)$。不含 $u'$ 或 $u''$ 的部分为 $(\mathcal L_k r_k)u=\lambda(k)r_ku$，恰被减去的项抵消。剩余两项除以 $r_k$ 后为
$$
 Du''+[b+2Dk+2D r_k'/r_k]u',
$$
正是新漂移 $b+2D(k+r_k'/r_k)$ 下的 Markov 生成元。

</div>

## 第四十二章习题解答

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

由 (41.6)，
$$
 \sup_k[kv-Dk^2-B|k|]\le I(v)
    \le\sup_k[kv-Dk^2+B|k|].
$$
对固定 $|k|$，选择 $k$ 与 $v$ 同号可使 $kv=|k||v|$。对 $u=|k|\ge0$，左侧最大化 $u(|v|-B)-Du^2$，最大值 $((|v|-B)_+)^2/(4D)$；右侧最大值 $(|v|+B)^2/(4D)$。故得到这两个界，均不依赖具体周期漂移形状。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

$\mathcal A=0$ 时 (41.8) 给 $\lambda(k)=\lambda(-k)$，故 Legendre 变换 $I$ 偶（将上确界参数换符号）。又 $\lambda$ 可微且偶，得 $\lambda'(0)=0$；由引理42.1 及后面唯一零点论证，$I(v)=0$ 恰在 $v=0$。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

$I(v)=(v-2)^2/4$，故 $I(3)=1/4$、$I(-3)=25/4$，差 $-6$。常漂移亲和积分 $\mathcal A=2L$，于是 (42.10) 右端为 $-(2L/L)\cdot3=-6$，一致。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

取 $v=\lambda'(0)$、$k=0$，终端倾斜概率 $\mathbb P_t^0$ 就是原概率。引理42.2 对每个 $\delta>0$ 给 $\mathbb P(|V_t-v|\ge\delta)\le2e^{-c_\delta t}$（充分大 $t$）。于是该概率趋零，得到依概率收敛。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

微分 $\lambda(k)=\lambda(-\mathcal A/L-k)$，用链式法则得 $\lambda'(k)=-\lambda'(-\mathcal A/L-k)$。取对称中心 $k_0=-\mathcal A/(2L)$，右边与左边互为相反数，故 $\lambda'(k_0)=0$。严格递增性保证这是唯一零点参数。由 (42.2)，$I(0)=0\cdot k_0-\lambda(k_0)=-\lambda(-\mathcal A/(2L))$。

</div>
