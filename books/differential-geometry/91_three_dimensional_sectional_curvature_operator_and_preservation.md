# 第九十一章　三维截面曲率的三个主分量能否一起保持非负

Ricci 曲率为每个向量汇总经过该向量的截面曲率，正 Ricci 因而并非正截面曲率的代名词。三维空间中虽然全部曲率由 Ricci 决定，这两种正性的条件仍不同。本章把三个主截面曲率重新组织为一个自伴算子，直接推出它的扩散与反应公式，然后使用上一章的张量比较方法对截面曲率本身作保号证明。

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

定义 $\operatorname{adj}(E)$ 为多项式
$$
 \operatorname{adj}(E)=E^2-(\operatorname{tr}E)E
      +\tfrac12\big((\operatorname{tr}E)^2-\operatorname{tr}(E^2)\big)I .
$$
在 $E$ 的任意正交主标架中，它的特征值分别为 $bc,ac,ab$。即使 $E$ 不可逆，这一多项式定义也有意义；不能只用 $\det(E)E^{-1}$ 定义零特征值处的表达式。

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
这里点态对角化仅为计算反应项；我们没有把时空变化的特征向量当成固定标架，因此不能把 (91.2) 直接写成三个特征值各自满足的标量 Laplace 方程。若改用协变张量 $D=gE$，考虑 $\partial_tg=-2P$，则
$$
 (\partial_t-\Delta)D=-2PE+2g(E^2+\operatorname{adj}(E)).
 \tag{91.3}
$$
其中 $PE$ 表示 $P$ 作用在第二输入上再乘 $E$；因为 $E=(R/2)I-B$ 与 $B$ 交换，该张量仍对称。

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
$$
 \boxed{K(\sigma,t)\ge\frac{\kappa_0}{1-4\kappa_0t}}
 \tag{91.4}
$$
对所有截面及上述光滑时间有效。因此不可能光滑延伸至 $t=1/(4\kappa_0)$。球面模型恰取这个上界。这个比较给下界而不控制最大截面曲率，所以不能把它单独用作所有正曲率解的圆化证明。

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
因为 $b\ge c>0$，括号内不超过 $1-(a+c)/a=-c/a<0$。所以在纯反应模型中，只要最大与最小还不相同，这个比值就在减小。它说明反应具有相对夹逼的倾向，尽管绝对数值可能都在增加。空间变化的 Ricci 流在 (91.2) 中还包含张量 Laplace；(91.6) 本身不是其特征值比的完整偏微分比较定理。要在真实流上证明相应夹逼，需要再建立对空间扩散与特征方向变化的控制。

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
