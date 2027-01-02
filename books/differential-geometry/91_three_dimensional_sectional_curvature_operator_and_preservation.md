# 第九十一章　三维截面曲率的三个主分量能否一起保持非负

Ricci 曲率将经过给定方向的截面曲率缩并，因而正 Ricci 曲率不等同于正截面曲率。尽管三维完整曲率张量由 Ricci 张量决定，两种正性条件仍不同。本章构造表示主截面曲率的自伴算子，推导其演化及代数反应，并利用张量最大值原理证明非负性及正性保持。

## 91.1 把三个截面从 Ricci 张量中取出来

设 $g(t)$ 为三维非空紧闭流形上给定的光滑 Ricci 流。沿用 $P=\operatorname{Ric}$、$R=\operatorname{tr}_gP$、$B=g^{-1}P$，定义自伴算子
$$
 E=(R/2)I-B,\qquad D=gE=(R/2)g-P.
 \tag{91.1}
$$
在一点取 Ricci 正交主标架，令
$$
 a=K_{23},\quad b=K_{13},\quad c=K_{12}.
$$
由 (89.7)，$B$ 的三个特征值分别为 $b+c,a+c,a+b$，$R=2(a+b+c)$，故 $E$ 的特征值恰为 $a,b,c$。第 89.3 节已经说明，Ricci 主标架下的三个坐标二平面之间的曲率算子混合项为零。因此任意单位二向量 $\zeta=x\,e_2\wedge e_3+y\,e_3\wedge e_1+z\,e_1\wedge e_2$ 的曲率二次型为
$$
 ax^2+by^2+cz^2 .
$$
在三维每个单位二向量都代表一个有向二平面：在任选单位体积定向后，它的 Hodge 对偶是一根单位向量，取其正交补即可。于是所有截面曲率非负当且仅当 $E\ge0$，也等价于 $D\ge0$。这一点态论证不要求流形本身全局定向。

任选点态定向，Hodge 星给出等距映射 $*:\Lambda^2T_xM\to T_xM$，其中 $*(e_2\wedge e_3)=e_1$、$*(e_3\wedge e_1)=e_2$、$*(e_1\wedge e_2)=e_3$。所以 $E$ 恰为曲率算子在此等距映射下的共轭；反转定向只将整个映射乘 $-1$，共轭所得算子不变。故此处用全局定义的 $E$ 无须在非定向流形上选择全局 Hodge 星。

定义 $\operatorname{adj}(E)$ 为多项式
$$
 \operatorname{adj}(E)=E^2-(\operatorname{tr}E)E
      +\tfrac12\big((\operatorname{tr}E)^2-\operatorname{tr}(E^2)\big)I .
$$
在 $E$ 的任意正交主标架中，其特征值分别为 $bc,ac,ab$。该多项式在 $E$ 不可逆时仍有定义，故不采用只适用于可逆算子的表达式 $\det(E)E^{-1}$ 作为一般定义。

由三维 Cayley–Hamilton 恒等式可验证 $E\operatorname{adj}(E)=\det(E)I$；在可逆情形与通常的伴随算子相符，而在奇异情形由其多项式延拓自然确定。

## 91.2 曲率算子的反应是平方与另两个截面的乘积

由 (86.2) 与 (89.4) 给
$$
 (\partial_t-\Delta)E=|P|^2 I-2g^{-1}\mathcal C_g(P).
$$
在 Ricci 主标架中，$\mathcal C_g(P)$ 的非对角项为零，因为三个不同坐标二平面的曲率混合项为零。第一对角分量由 (89.6) 得
$$
 \begin{aligned}
 ((\partial_t-\Delta)E)^1{}_1
   &=(b+c)^2+(a+c)^2+(a+b)^2
                              -2[c(a+c)+b(a+b)]\\
   &=2(a^2+bc).
 \end{aligned}
$$
另两方向由循环置换得到 $2(b^2+ac)$、$2(c^2+ab)$，所以整个混合算子的演化恰为
$$
 \boxed{(\partial_t-\Delta)E=2(E^2+\operatorname{adj}(E)).}
 \tag{91.2}
$$
点态对角化仅用于计算代数反应项，时空变化的特征向量并不构成固定标架，故 (91.2) 不能直接解释为各特征值的标量 Laplace 方程。若改用协变张量 $D=gE$，利用 $\partial_tg=-2P$ 得
$$
 (\partial_t-\Delta)D=-2PE+2g(E^2+\operatorname{adj}(E)).
 \tag{91.3}
$$
其中 $PE$ 表示 $P$ 作用在第二输入上再乘 $E$；因为 $E=(R/2)I-B$ 与 $B$ 交换，该张量仍对称。

在坐标中，$D_{ij}=g_{ik}E^k{}_j$，$\partial_tD_{ij}=(-2P_{ik})E^k{}_j+g_{ik}\partial_t E^k{}_j$，而空间 Laplace 由 $\nabla g=0$ 给 $\Delta D=g\Delta E$。这直接核对了额外的度量变分项及其符号。

这个反应公式在圆球上给 $a=b=c=\kappa$，纯反应为 $4\kappa^2$，与三维 Einstein 伸缩解 $\kappa(t)=\kappa_0/(1-4\kappa_0t)$ 的导数吻合。对于二维球面与一维平直流形的积，选第一个方向为直线，有 $E$ 特征值 $(\kappa,0,0)$，(91.2) 的反应为 $(2\kappa^2,0,0)$，也吻合只缩放二维球面因子的 Ricci 流。

## 91.3 非负截面曲率的张量比较

设初始所有截面曲率非负，即 $D(0)\ge0$。固定任意已有光滑的紧时间段，令 $U=D+\delta g$，$\delta=\epsilon e^{Ct}>0$，小到全段 $\delta\le1$。若存在首次零方向，取正交标架使 $U$ 特征值为 $(0,\beta,\gamma)$，$\beta,\gamma\ge0$，于是 $E$ 特征值为 $(-\delta,\beta-\delta,\gamma-\delta)$。注意由 (91.3) 可得
$$
 (\partial_t-\Delta)U
       =-2P(E+\delta I)+2g(E^2+\operatorname{adj}(E))+\delta'g .
$$
在零方向 $v=e_1$，第一项消失，因为 $(E+\delta I)v=0$。因此
$$
 \begin{aligned}
 ((\partial_t-\Delta)U)(v,v)
  &=2(\delta^2+(\beta-\delta)(\gamma-\delta))+C\delta\\
  &=2\beta\gamma-2\delta(\beta+\gamma)+4\delta^2+C\delta .
 \end{aligned}
$$
给定紧时间段内 $E$ 有一致界，所以 $\beta+\gamma$ 在 $\delta\le1$ 时具有与 $\epsilon$ 无关的上界。选 $C>2\sup(\beta+\gamma)$ 的统一估计，再择 $\epsilon$ 足够小，以上导数严格正。由 (90.1) 排除首次零方向，令 $\epsilon\downarrow0$ 得 $D\ge0$。借助第 91.1 节的等价性，这证明了三维非负截面曲率在光滑 Ricci 流上保持。

可先取 $M_0=\sup|E|_g$（在所选紧时空区间），因 $\beta,\gamma\le M_0+1$，选 $C=4(M_0+1)+1$ 后，再令 $\epsilon\le e^{-CT}$。于是零方向的下界至少为 $(C-2(\beta+\gamma))\delta>0$，其中常数的选择不依赖趋零扰动。

## 91.4 严格正时的最小截面下界

若初始所有截面曲率至少 $\kappa_0>0$，则 $E(0)\ge\kappa_0 I$。令
$$
 y(t)=\frac{\kappa_0}{1-4\kappa_0 t},
$$
只在分母为正且流光滑的区间使用。证明 $E\ge y I$：取 $U=D-(y-\delta)g$，其中 $\delta=\epsilon e^{Ct}$，选小到 $r=y-\delta>0$。初时正定，首次零方向则给 $E$ 特征值 $(r,b,c)$，$b,c\ge r$。如前节，
$$
 ((\partial_t-\Delta)U)(v,v)=2(r^2+bc)-y'+\delta'
                        \ge4(y-\delta)^2-4y^2+C\delta
                        =(C-8y)\delta+4\delta^2 .
$$
在任意给定紧光滑区间选 $C>8\sup y$ 即严格正，矛盾。故 $\epsilon\downarrow0$ 得

具体地，在紧子区间 $[0,T]$ 且 $T<1/(4\kappa_0)$，先取 $C>8\max y$，再取 $\epsilon<\kappa_0e^{-CT}$，即可保证全区间 $y-\delta>0$，所以此前关于 $bc\ge r^2$ 及扰动的估计均适用。
$$
 \boxed{K(\sigma,t)\ge\frac{\kappa_0}{1-4\kappa_0t}}
 \tag{91.4}
$$
该估计适用于所有截面及上述光滑时间区间。因此流不能光滑延伸至 $t=1/(4\kappa_0)$，球面收缩模型实现此时间上界。该比较不控制最大截面曲率，不能单独推出任意正曲率解的圆化。

## 91.5 在纯反应模型中，三个正截面怎样接近

为区分反应项的机制和扩散项的任务，单独考虑正数的常微分方程系统
$$
 a'=2(a^2+bc),\quad b'=2(b^2+ac),\quad c'=2(c^2+ab).
 \tag{91.5}
$$
只在其局部光滑解上作比较。如果初始 $a\ge b\ge c>0$，第一个差满足 $(a-b)'=2(a+b-c)(a-b)$，第二个差满足 $(b-c)'=2(b+c-a)(b-c)$，所以每个差都等于初始差乘一个正指数；顺序保持。严格正性也保持：先假设三者为正，则三导数均正，因而不可能有首次降至零的时刻。

直接求最大与最小的对数比值导数，
$$
 \begin{aligned}
 \frac d{dt}\log(a/c)
  &=2(a-c)+2b\left(\frac ca-\frac ac\right)\\
  &=2(a-c)\left(1-\frac{b(a+c)}{ac}\right)\le0.
 \end{aligned}
 \tag{91.6}
$$
由 $b\ge c>0$，括号内不超过 $1-(a+c)/a=-c/a<0$。因此在纯反应模型中，最大值与最小值不同之时，其比值严格减小，即使绝对曲率数值仍在增大。空间变化的 Ricci 流在 (91.2) 中还含张量 Laplace 项；(91.6) 不是完整的偏微分特征值比较结论，还需控制空间扩散及特征方向变化。

对纯反应系统还可进一步量化上述相对夹挤。设 $Q=a/c\ge1$，则 (91.6) 给 $Q'\le-2c(Q-1)$。又由 $a,b\ge c$，有 $c'\ge4c^2$，故在共同存在且分母为正的时间内 $c(t)\ge c_0/(1-4c_0t)$。积分得到
$$
 0\le Q(t)-1\le(Q(0)-1)\exp\left(-2\int_0^t c(s)\,ds\right)
               \le(Q(0)-1)\sqrt{1-4c_0t}.
$$
若解确实趋近该比较时间，则比例趋于一；不过实际纯反应解可能更早发散，该估计并不单独排除此情形，更不能直接推广到偏微分系统。

## 习题

<div data-mb-exercise="ch91-ex01">

**练习 91.1。** 用三个截面值 $a,b,c$ 重新求标量曲率 $R$ 和 $|P|^2$。从 (91.2) 取迹推回 $(\partial_t-\Delta)R=2|P|^2$，以此核对 (91.2) 的系数二。

</div>

<div data-mb-exercise="ch91-ex02">

**练习 91.2。** 若三维点态 Ricci 特征值全正，但最大值大于其余两个特征值的和，证明必有负截面曲率。写出非负截面曲率和非负 Ricci 对 $(a,b,c)$ 的全部线性不等式，并比较两个锥。

</div>

<div data-mb-exercise="ch91-ex03">

**练习 91.3。** 对初始截面曲率为 $\kappa_0>0$ 的三维圆球，直接以半径平方求 Ricci 流，验证 (91.4) 及最小截面下界时间的等号。在曲率恒为 $1$ 的单位三球上，光滑收缩时间是多少？

</div>

<div data-mb-exercise="ch91-ex04">

**练习 91.4。** 对纯反应系统 (91.5) 的最大与最小初值 $a_0\ge c_0>0$，假定中间值保持夹在二者之间。由 $c'$ 的下界证明有限正时间内的最小截面比较，并结合 (91.6) 给出在存在区间上的最大截面与最小截面之比的估计。

</div>

<div data-mb-exercise="ch91-ex05">

**练习 91.5。** 假设 $D(0)\ge0$ 且 $D=0$ 在某个时刻处处成立。证明作为三维曲率张量，此时完整曲率为零；再从这一时刻开始利用练习 89.3 说明以后已有光滑 Ricci 流必须保持平坦。区分“某点有一个零截面”与“全局曲率张量为零”。

</div>

[查看本章题解](SOLUTIONS.md#第九十一章)
