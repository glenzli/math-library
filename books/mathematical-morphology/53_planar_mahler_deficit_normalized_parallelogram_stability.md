# 第五十三章　面积乘积接近八时，凸体为什么必须接近平行四边形

上一章证明了中心对称平面凸体的 Mahler 下界和全部等号情形。现在研究一个小的正缺额 $\mathfrak d=|K||K^\circ|-8$：是否可以从它推出对平行四边形的接近程度？本章用一个完全初等的定量论证，在最大行列式坐标归一化下给出 $O(\sqrt{\mathfrak d})$ 的近等号夹逼。证法复用象限乘积下界，先将面积余量换成 Hausdorff 距离，再控制各象限最大坐标和，最后用跨象限比例和行列式约束排除不一致的极端。常数仅求明确，不声称最优。

## 53.1　从总缺额分离出每对面积余量

沿用 (52.1) 的归一化，故 $D_1\subseteq K\subseteq S$，且任意 $x,y\in K$ 有 $|\det(x,y)|\le1$。记上一章两象限的原体和极体面积为 $A_i,P_i$，$i=1,2$。定义

$$
 \delta_i=A_iP_i-\frac12\ge0,\qquad
 \mathfrak d=|K||K^\circ|-8\ge0.
$$

**引理 53.1（局部乘积与跨象限比例的缺额）。** 有

$$
 \mathfrak d\ge
 4(\delta_1+\delta_2)
 +4\big(\sqrt{A_1P_2}-\sqrt{A_2P_1}\big)^2.
 \tag{53.1}
$$

**证明。** 展开面积乘积：

$$
 \begin{aligned}
 \mathfrak d/4
 &=(A_1+A_2)(P_1+P_2)-2\\
 &=\delta_1+\delta_2+A_1P_2+A_2P_1-1 .
 \end{aligned}
$$

又

$$
 A_1P_2+A_2P_1
 =(\sqrt{A_1P_2}-\sqrt{A_2P_1})^2+
      2\sqrt{(A_1P_1)(A_2P_2)}.
$$

最后一项由各乘积至少 $1/2$ 而至少一，得 (53.1)。证毕。

在任一象限先反射至第一象限，记原部分 $C$、极部分 $P$、面积 $A,P_0$（$P_0$ 是数值而非集合），最大坐标和 $s$、比较凸包 $T$ 与 $U$，均如52.3节。令 $\delta=AP_0-1/2$。由 (52.2) 与非负性，

$$
 \begin{aligned}
 \delta
 &=AP_0-\tfrac12\\
 &=(A-s/2)(P_0-1/s)
        +\frac{A-s/2}{s}
        +\frac{s}{2}(P_0-1/s).
 \end{aligned}
$$

故

$$
 0\le A-|T|\le s\delta\le2\delta,\qquad
 0\le P_0-|U|\le2\delta/s\le2\delta.
 \tag{53.2}
$$

再由 (53.1) 有每个 $\delta_i\le\mathfrak d/4$。所以两象限各自的两个面积余量都不超过 $\mathfrak d/2$。

## 53.2　包含的象限凸体：面积余量控制 Hausdorff 距离

**引理 53.2（一个带公共内圆盘的面积控制）。** 若 $T_0\subseteq U\subseteq V\subseteq[0,1]^2$ 为平面紧凸集（$T_0$ 为上一章的单位直角三角形），则

$$
 d_H(V,U)^2\le4\sqrt2\, (|V|-|U|).
 \tag{53.3}
$$

**证明。** 因包含关系，Hausdorff 距离是 $\max_{q\in V}\operatorname{dist}(q,U)$，最大值由紧性取得。若其为零，结论成立。否则取实现最大距离的 $q$、最近点 $p\in U$，令 $\eta=|q-p|>0$、$n=(q-p)/\eta$。凸投影的最近点条件给 $n^{\mathsf T}(x-p)\le0$ 对所有 $x\in U$ 成立（可在从 $p$ 到 $x$ 的线段上对距离平方取右导数）。因此过 $p$ 与 $n$ 垂直的直线支撑 $U$；$q$ 在其外侧、距直线 $\eta$。

$T_0$ 含中心 $c=(1/4,1/4)$、半径 $\rho=1/4$ 的闭圆盘，因为该圆盘距三个边界半平面均在允许距离内。取圆盘过 $c$ 且垂直于 $n$ 的直径线段，长 $2\rho$，它包含在 $U$。记 $h=n^{\mathsf T}(p-c)>0$（至少为 $\rho$）。由 $V$ 凸，$q$ 与这条直径所张成的三角形在 $V$。支撑线将三角形在外侧切出一个相似小三角形，其高为 $\eta$、底为 $2\rho\,\eta/(\eta+h)$。这个小三角形内部位于 $U$ 外，故

$$
 |V|-|U|\ge\frac{\rho\,\eta^2}{\eta+h}.
$$

又 $\eta+h=n^{\mathsf T}(q-c)\le|q-c|\le\sqrt2$，因 $q,c$ 都在单位正方形中。代入 $\rho=1/4$，得到 (53.3)。证毕。

对上节的 $T\subseteq C$ 应用该引理及 (53.2)，得

$$
 \eta:=d_H(C,T)\le(4\sqrt2\cdot\mathfrak d/2)^{1/2}
 \le2\sqrt{\mathfrak d}.
 \tag{53.4}
$$

这里最后一步采用方便的略宽常数，因为 $2\sqrt2\le4$。不要求凸体边界可微，适用于多边形及其极限。

## 53.3　象限最大坐标和必须接近一或二

记对于仅定义在第一象限的凸体 $C$，其象限极为 $C^*$，如第52.2节。即使比较凸包 $T$ 本身不是原点内点的全空间凸体，象限极 $T^*$ 仍按所有非负向量上的内积约束定义。$T\subseteq C\subseteq T+\eta B_2^2$ 给

$$
 h_T(y)\le h_C(y)\le h_T(y)+\eta|y| .
$$

对任意 $y\in Q$，因 $T$ 含 $e_1,e_2$，$h_T(y)\ge\max(y_1,y_2)\ge|y|/\sqrt2$，故

$$
 (1+\sqrt2\eta)^{-1}T^*\subseteq C^*\subseteq T^* .
$$

又 $T^*\subseteq[0,1]^2$，因此

$$
 |T^*|-|C^*|
 \le |T^*|\big(1-(1+\sqrt2\eta)^{-2}\big)
 \le2\sqrt2\eta.
 \tag{53.5}
$$

最后使用 $1-(1+x)^{-2}\le2x$ 对 $x\ge0$（例如对 $2(1+x)^{-3}$ 从零积分上界为二）。

**命题 53.3（象限端点接近）。** 若 $0\le\mathfrak d\le1$，则每个象限的 $s\in[1,2]$ 满足

$$
 \min(s-1,2-s)\le60\sqrt{\mathfrak d}.
 \tag{53.6}
$$

**证明。** 若 $s=1$ 或 $s=2$，结论显然。否则由 (52.3) 的显式比较、(53.2)、(53.4)、(53.5) 以及 $P=C^*$，

$$
 \begin{aligned}
 \frac{(s-1)(2-s)}{2s}
 &\le |T^*|-1/s\\
 &=(|T^*|-|P|)+(|P|-1/s)\\
 &\le2\sqrt2\eta+\mathfrak d/2
 \le 4\sqrt2\sqrt{\mathfrak d}+\mathfrak d/2
 \le7\sqrt{\mathfrak d}.
 \end{aligned}
$$

因 $s\le2$，有 $(s-1)(2-s)\le28\sqrt{\mathfrak d}$。两因子非负且和一，因此其较大者至少 $1/2$，较小者不超过乘积的两倍，即 $\min(s-1,2-s)\le56\sqrt{\mathfrak d}$。放宽到六十即得 (53.6)。证毕。

这给出了“接近三角形或接近正方形”的两支可能性。还必须判断两个象限能否分别处于不同的支，否则组合后未必接近平行四边形。

## 53.4　跨象限比例及最大行列式排除不一致形状

取 $0\le\mathfrak d\le10^{-8}$。由 (53.6)，每个象限的 $s_i$ 必有 $s_i\le1.1$ 或 $s_i\ge1.9$，因为 $60\sqrt{\mathfrak d}\le0.006<0.1$。

先假设两象限处在不同分支，把较近正方形的一象限标记为 $i$，另一象限标记为 $j$。由 (52.2)、(53.2) 有

$$
 \begin{aligned}
 A_i&\ge s_i/2\ge0.95, & P_i&\le1/s_i+\mathfrak d/2<0.53,\\
 A_j&\le s_j/2+\mathfrak d/2<0.56,&P_j&\ge1/s_j>0.90 .
 \end{aligned}
$$

所以 $\sqrt{A_iP_j}>0.90$，而 $\sqrt{A_jP_i}<0.55$。两者之差大于 $0.35$，(53.1) 给 $\mathfrak d>4(0.35)^2=0.49$，矛盾。故两象限必处于同一分支。

再假设两个相邻象限都接近正方形，即 $s_1,s_2\ge1.9$。取实现最大坐标和的点 $p=(a,b)$ 位于第一象限，$q=(-c,d)$ 位于第二象限，其中 $a,b,c,d\in[0,1]$，且 $a+b=s_1$、$c+d=s_2$。每个坐标都至少 $0.9$，因此

$$
 \det(p,q)=ad+bc\ge2(0.9)^2=1.62>1.
$$

这与最大行列式归一化 (52.1) 的约束矛盾。因此只能两个象限都在接近三角形的一支，且由 (53.6) 进一步得到 $s_i\le1+60\sqrt{\mathfrak d}$。中心对称使其他两象限满足同样的界。

## 53.5　归一化稳定性定理

**定理 53.4（平面中心对称 Mahler 的初等平方根稳定性）。** 设 $K_0$ 为原点中心对称平面凸体，$\mathfrak d=|K_0||K_0^\circ|-8\le10^{-8}$。以第52.1节的最大行列式向量组作可逆线性归一化 $L$，则

$$
 D_1\subseteq LK_0\subseteq
       (1+60\sqrt{\mathfrak d})D_1 .
 \tag{53.7}
$$

因此存在原点中心的平行四边形 $T=L^{-1}D_1$ 满足

$$
 T\subseteq K_0\subseteq(1+60\sqrt{\mathfrak d})T .
 \tag{53.8}
$$

归一化后的 Euclidean Hausdorff 距离亦满足 $d_H(LK_0,D_1)\le60\sqrt{\mathfrak d}$。

**证明。** 由 (50.7) 线性归一化保持 $\mathfrak d$。在归一化坐标下，(52.1) 保证菱形内含。又第53.4节证明任意象限的最大绝对坐标和都不超过 $1+60\sqrt{\mathfrak d}$，即对任意 $x\in LK_0$ 有 $|x_1|+|x_2|\le1+60\sqrt{\mathfrak d}$。这就是 (53.7)。线性反变换给 (53.8)。最后若 $x$ 位于放大的菱形中，取 $y=x/(1+60\sqrt{\mathfrak d})$ 属于 $D_1$；由 $|y|\le |y_1|+|y_2|\le1$ 得 $|x-y|\le60\sqrt{\mathfrak d}$，于是得 Hausdorff 界。证毕。

这个结论给的是相对线性几何距离，而非原坐标下的绝对长度控制（例如将平行四边形作任意大线性拉伸，面积乘积不变，但原坐标长度尺度变化）。对原体取极还给

$$
 (1+60\sqrt{\mathfrak d})^{-1}T^\circ
          \subseteq K_0^\circ\subseteq T^\circ
$$

由第五十章的包含反转立即得到。本章的常数六十和阈值 $10^{-8}$ 仅用于展示明确的定量机制，未宣称最优；尤其也未声称平方根的指数是最佳稳定性指数。

## 习题

<div data-mb-exercise="ch53-ex01">

**53.1　缺额产生的数值界。** 若归一化凸体的 $\mathfrak d=10^{-8}$，给出每个象限的局部乘积缺额上界、比较凸包面积余量上界、(53.4) 的 Hausdorff 上界和 (53.7) 的相对膨胀因子。

</div>

<div data-mb-exercise="ch53-ex02">

**53.2　一个显式六边形族。** 对 $0<t\le1$，令 $K_t$ 为 $\pm e_1,\pm e_2,\pm(1,t)$ 的凸包。证明该坐标满足 (52.1) 的最大行列式条件，计算 $|K_t|$、$|K_t^\circ|$ 及 $\mathfrak d$。

</div>

<div data-mb-exercise="ch53-ex03">

**53.3　显式六边形的相对形变。** 对上一题的 $K_t$，证明 $D_1\subseteq K_t\subseteq(1+t)D_1$，解释此例中相对形变的 $t$ 尺度与 $\mathfrak d$ 的关系。

</div>

<div data-mb-exercise="ch53-ex04">

**53.4　面积差为零就完全相等。** 利用引理53.2而不引用边界光滑性，证明若 $T_0\subset U\subset V\subset[0,1]^2$ 为紧凸集且 $|U|=|V|$，则 $U=V$。

</div>

<div data-mb-exercise="ch53-ex05">

**53.5　极体的相对稳定。** 若已知 $T\subset K\subset(1+\epsilon)T$，其中 $T,K$ 均以原点为中心对称凸体且 $\epsilon\ge0$，求对应的极体夹逼及其面积比例界。

</div>

[查看本章题解](SOLUTIONS.md#第五十三章)
