# 第十一章　把半长轴和近心方向放进同一组正则坐标

第七章用面积积分找到了径向作用量，也知道 Kepler 椭圆的两个频率恰好相同。但还缺一件事：能否真正写出与作用量成对的角，并证明它们保留 Hamilton 方程？本章用一行典范一形式的恒等式来核对。它也解释了为什么均匀增长的是平近点角，为什么近心方向不动，以及为什么不能简单把瞬时极角当成均匀角。

## 11.1 四个候选坐标

仍按单位约化质量记引力参数为 $\kappa$，极坐标为 $(\rho,\theta)$，动量是 $p_\rho=\dot\rho$ 与有向角动量 $h>0$。取非圆的有界顺行椭圆，半长轴 $a$、偏心率 $0<e<1$，定义
$$
\Lambda=\sqrt{\kappa a},\qquad s=\sqrt{1-e^2}=h/\Lambda,\qquad
\ell=\chi-e\sin\chi.
$$
这里 $\chi$ 是偏近点角，$\ell$ 是平近点角，$g$ 是近心点相对于固定轴的方向。若 $f$ 是自近心点量起的真近点角，则 $\theta=g+f$。缩写 $C=\cos\chi,\ S=\sin\chi,\ W=1-eC>0$ 后，椭圆参数式给出
$$
\rho=\frac{\Lambda^2}{\kappa}W,\qquad
p_\rho=\frac{\kappa}{\Lambda}\frac{eS}{W},\qquad
e^{if}=\frac{C-e+i s S}{W}.
\tag{11.1}
$$
第一式和第三式来自同一条椭圆的极径、幅角。第二式由第四章的 $\dot\chi=n/W$、$n=\sqrt{\kappa/a^3}$ 求 $\dot\rho$ 得到。角均按 $2\pi$ 取模；写微分时可在任一局部选实值提升。

## 11.2 保留的是微分，不必逐项保留一形式

**定理 11.1（平面 Delaunay 坐标）。** 在上述相空间中，$(\ell,\Lambda)$ 与 $(g,h)$ 是两对正则角–动量变量。具体有
$$
p_\rho\,d\rho+h\,d\theta
=\Lambda\,d\ell+h\,dg+d(2\Lambda e\sin\chi).
\tag{11.2}
$$

**证明。** 首先令 $w=C-e+i sS$，注意 $|w|=W$。对非零复数求幅角微分 $df=\operatorname{Im}(\overline w\,dw)/|w|^2$，得到
$$
df=\frac{s}{W}\,d\chi+\frac{S}{sW}\,de.
$$
例如 $\operatorname{Im}(\overline w\,\partial_\chi w)=s(C(C-e)+S^2)=sW$；对 $e$ 求导，虚部为 $sS-(C-e)eS/s=SW/s$，给出另一系数。另一方面，由 (11.1) 得
$$
p_\rho\,d\rho=2eS\,d\Lambda-\frac{\Lambda eSC}{W}\,de
+\frac{\Lambda e^2S^2}{W}\,d\chi.
$$
将 $h\,df=\Lambda s\,df$ 加上，$de$ 项化为 $\Lambda S$，$d\chi$ 项化为 $\Lambda(1+eC)$，因为 $s^2+e^2 S^2=(1-eC)(1+eC)$。再减去 $\Lambda\,d\ell=\Lambda W\,d\chi-\Lambda S\,de$，所得正是 $d(2\Lambda eS)$。加入 $h\,dg$ 即得等式。

这四个量确实给出坐标：由 $\Lambda>h>0$ 唯一恢复 $a,e$；由严格递增且每圈增加 $2\pi$ 的 $\chi\mapsto\chi-e\sin\chi$ 恢复 $\chi$；再用 (11.1) 和 $g$ 恢复位置、动量。反向从能量、角动量和非零偏心率向量恢复 $\Lambda,h,g$；真近点角和公式 (11.1) 又恢复 $\chi$（从 $\cos f,\sin f$ 反求 $\cos\chi,\sin\chi$，例如 $C=(e+\cos f)/(1+e\cos f)$、$S=s\sin f/(1+e\cos f)$）。所有分母在 $0<e<1$ 时非零。取 (11.2) 的外微分，恰当的全微分项消掉，故保留辛形式。

## 11.3 均匀角和近心方向各走各的

有界 Kepler 能量是 $H=-\kappa/(2a)=-\kappa^2/(2\Lambda^2)$。在这组正则坐标下，Hamilton 方程为
$$
\dot\ell=\frac{\partial H}{\partial\Lambda}
=\frac{\kappa^2}{\Lambda^3}=n,\qquad
\dot g=\frac{\partial H}{\partial h}=0,\qquad
\dot\Lambda=\dot h=0.
\tag{11.3}
$$
$g$ 不动并不意味着瞬时极角匀速：$\dot\theta=h/\rho^2$ 仍随 $\rho$ 变化。平近点角是通过偏近点角加上面积修正得到的均匀时钟；把它与近心方向相加，可以换回第七章的两个等频角。

具体说，令 $J_r=\Lambda-h$。不计 (11.2) 的全微分项，$\Lambda d\ell+h\,dg=J_r\,d\ell+h\,d(\ell+g)$。与径向作用量 $J_r$ 成对的是 $\ell$，与角动量 $h$ 成对的是 $\ell+g$；二者每圈都前进 $2\pi$。圆轨道上仍能给出 $\Lambda=h$，但 $g$ 本身没有唯一值。下一章把不适合越过圆轨道的两个量 $(J_r,g)$ 换掉。

## 习题

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 取 $\kappa=1,\ a=4,\ e=3/5$。求 $\Lambda,h,J_r$ 与 $\dot\ell,\dot g$。偏近点角 $\chi$ 是否也作匀速运动？

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 在 $\chi=\pi/2,\ e=3/5$ 时，求 $\cos f,\sin f,\partial_\chi f,\partial_e f$。说明取偏导时保留什么不变。

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 求近、远心点的 $\rho,p_\rho$。在近心点，(11.2) 右端的全微分原函数是零，沿 $\chi$ 改变的导数也是零吗？

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 直接对比一形式，把坐标换成作用量 $J_r,h$，给出对应的角及两角的变化率。说明为什么不能用瞬时极角简单替代第二个角。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 固定 $\Lambda,h,g$，沿一次完整运动对 (11.2) 积分。只用两角的圈数与全微分原函数的周期性重新求 $\oint p_\rho\,d\rho$。

</div>

[本章习题解答](SOLUTIONS.md#第十一章)
