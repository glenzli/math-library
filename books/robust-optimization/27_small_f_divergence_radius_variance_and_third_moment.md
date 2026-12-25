# 第二十七章　散度预算很小时，为什么先看见方差，下一阶才区分散度和偏斜

上一章由一个一般严格凸的散度求出了最坏有限概率分布。若只允许相对于参考分布作很小改动，不同散度往往都有平方根预算的期望增长，首项由参考读数的方差决定。但这个相同的量级并不表示它们等价：下一阶会记录散度生成函数在一附近的三阶导数以及读数的中心三阶矩。本章从倾斜乘子展开出发，给出这些系数及余项的明确渐近，并说明这些式子使用的是局部的非截断分支。

## 27.1　小预算将权重限制在一的附近

沿用上一章的有限情景、参考概率 $p_i>0$ 与读数 $l_i$。假定读数不全相同，并且 $\varphi$ 在一的邻域中为 $C^3$，记
$$
 A=\varphi''(1)>0,\qquad B=\varphi'''(1),\qquad
 \bar l=\sum_i p_i l_i,\quad y_i=l_i-\bar l,
 \quad \sigma^2=\sum_i p_i y_i^2>0,\quad M_3=\sum_i p_i y_i^3 .
 \tag{27.1}
$$
由于 $\varphi$ 严格凸、在一唯一取最小值零，并且全部归一权位于有界盒 $0\le z_i\le1/p_i$ 中，当总预算趋零时，每个最优权必趋一。具体地，若存在一列可行权在某一坐标始终与一相隔固定正距离，紧性给收敛子列，其极限散度零却不等于全一权，矛盾。于是充分小预算下所有最优权严格正，零端斜率不会触发截断。

记 $\chi(t)=(\varphi')^{-1}(t)$ 在零附近的一段分支。由 $\varphi'$ 在一处为零、导数 $A>0$，逆函数定理给 $\chi$ 为 $C^2$ 且
$$
 \chi(0)=1,\qquad \chi'(0)=1/A,\qquad
 \chi''(0)=-B/A^3 .
$$
因此
$$
 \chi(s)=1+\frac{s}{A}-\frac{B}{2A^3}s^2+o(s^2)
                   \quad(s\to0).
 \tag{27.2}
$$

## 27.2　用小乘子倒数构造归一化倾斜

令 $t=1/\lambda>0$ 为上一章正预算乘子的倒数。为了严格得到小预算的局部解，不需要先假设最优 $\lambda$ 一定趋无穷；可以从 $t=0$ 直接构造临近归一的权，再由散度预算识别最优曲线。设 $\eta=\bar l+c(t)$，寻找
$$
 z_i(t)=\chi\big(t(y_i-c(t))\big),\qquad \sum_i p_i z_i(t)=1 .
 \tag{27.3}
$$

**引理 27.1（局部归一化展开）。** 存在 $t=0$ 附近的 $C^1$ 函数 $c(t)$，$c(0)=0$，使 (27.3) 的归一条件成立，且当 $t\downarrow0$，
$$
 c(t)=-\frac{B\sigma^2}{2A^2}t+o(t),\qquad
 z_i(t)=1+\frac{y_i}{A}t
         -\frac{B}{2A^3}(y_i^2-\sigma^2)t^2+o(t^2).
 \tag{27.4}
$$

**证明。** 将归一条件减去一再除以 $t$，定义
$$
 F(t,c)=\sum_i p_i\int_0^1
            \chi'(st(y_i-c))(y_i-c)ds .
$$
由一元基本微积分，该式在 $t\ne0$ 时等于 $\sum_i p_i[\chi(t(y_i-c))-1]/t$，但在 $t=0$ 也有 $C^1$ 延拓，因 $\chi$ 为 $C^2$。且 $F(0,c)=-c/A$，因此 $F(0,0)=0,\ \partial_c F(0,0)=-1/A\ne0$。隐函数定理给出 $C^1$ 的 $c(t)$。又
$$
 \partial_t F(0,0)=\frac{\chi''(0)}2\sum_i p_i y_i^2
                 =-\frac{B\sigma^2}{2A^3}.
$$
由隐函数求导得 $c'(0)=-B\sigma^2/(2A^2)$，即第一式。将它代回 (27.2) 的参数 $s=t(y_i-c(t))$，展开至二阶得 (27.4) 的第二式。情景数有限，所有小余项可以在这些情景中统一处理。$\square$

对于充分小正 $t$，$z_i(t)>0$，取 $\epsilon(t)=\sum_i p_i\varphi(z_i(t))$。它由 (27.3) 的归一方程和 $\varphi'(z_i(t))=t(y_i-c(t))$ 满足上一章的最优条件。更直接地说，对任意权向量逐项用凸性，(27.3) 的权给出 $\sum p_i l_i z-\lambda\sum p_i\varphi(z_i)$ 在归一约束下的最大值（乘子 $\lambda=1/t$ 正且一阶条件成立）。因此对于预算恰为 $\epsilon(t)$，这一权必达到最坏期望。值域中的小预算是否全部由这些 $t$ 对应，接下来用单调性确认。

## 27.3　预算和期望的两个展开

**定理 27.2（小散度预算的精确二阶期望）。** 在第27.1节的假设下，当 $\epsilon\downarrow0$，
$$
 W(\epsilon)=\bar l+
     \sqrt{\frac{2\sigma^2}{A}\epsilon}
        -\frac{B M_3}{3A^2\sigma^2}\epsilon+o(\epsilon).
 \tag{27.5}
$$
这里 $\sigma^2$ 是读数的参考方差，$M_3$ 是其中心三阶矩。

**证明。** 写 $w_i(t)=z_i(t)-1$。由归一化 $\sum_i p_iw_i=0$，期望增加量等于 $\sum_i p_i y_i w_i$。把 (27.4) 代入，利用 $\sum_i p_i y_i=0$，
$$
 \sum_i p_i l_i z_i(t)-\bar l
       =\frac{\sigma^2}{A}t-\frac{B M_3}{2A^3}t^2+o(t^2).
 \tag{27.6}
$$
对散度展开使用 $\varphi(1+w)=Aw^2/2+Bw^3/6+o(w^3)$，再由 (27.4)，
$$
 \begin{aligned}
 \sum_i p_i w_i(t)^2&=\frac{\sigma^2}{A^2}t^2
                       -\frac{B M_3}{A^4}t^3+o(t^3),\\
 \sum_i p_i w_i(t)^3&=\frac{M_3}{A^3}t^3+o(t^3).
 \end{aligned}
$$
故
$$
 \epsilon(t)=\frac{\sigma^2}{2A}t^2-\frac{B M_3}{3A^3}t^3+o(t^3).
 \tag{27.7}
$$
因为 $\sum_i p_i z_i'(t)=0$，其导数由 (27.3) 及 $\varphi'(z_i(t))$ 有
$$
 \epsilon'(t)=t\sum_i p_i(y_i-c(t))z_i'(t)
             =t\sum_i p_i y_i z_i'(t)
             =t(\sigma^2/A+o(1)).
$$
所以对充分小的 $t>0$，$\epsilon'(t)>0$，且 $\epsilon(0)=0$。局部正倾斜确实覆盖所有充分小的正预算。由上一节的最优性检验，这时 (27.6) 左侧就是 $W(\epsilon(t))-\bar l$。

令 $C_2=\sigma^2/(2A)>0$、$C_3=-B M_3/(3A^3)$、$s=\sqrt{\epsilon/C_2}$。由 (27.7)，$s=t+(C_3/(2C_2))t^2+o(t^2)$；它给
$$
 t=s-\frac{C_3}{2C_2}s^2+o(s^2)
    =\frac{\sqrt{2A\epsilon}}{\sigma}
         +\frac{2B M_3}{3A\sigma^4}\epsilon+o(\epsilon).
$$
将这个式子代回 (27.6)，平方根项为 $\sqrt{2\sigma^2\epsilon/A}$，预算的一阶项合成系数为
$$
 \frac{\sigma^2}{A}\frac{2B M_3}{3A\sigma^4}
          -\frac{B M_3}{2A^3}\frac{2A}{\sigma^2}
        =-\frac{B M_3}{3A^2\sigma^2}.
$$
这就得到 (27.5)。$\square$

证明中的假设 $A>0$ 不能仅由严格凸性推出：严格凸函数也可能在一处二阶导数为零，例如 $\varphi(s)=(s-1)^4$。这时局部散度不是二次型主导，需要不同的缩放，不能套用平方根预算公式。

## 27.4　不同散度及读数偏斜如何影响下一项

对相对熵生成函数 $\varphi(z)=z\log z-z+1$，有 $A=1,B=-1$，故
$$
 W_{\rm KL}(\epsilon)=\bar l+\sigma\sqrt{2\epsilon}
                     +\frac{M_3}{3\sigma^2}\epsilon+o(\epsilon).
$$
当参考读数有正的中心三阶矩时，下一个修正为正；负的中心三阶矩则相反。对半平方散度 $\varphi(z)=(z-1)^2/2$，有 $A=1,B=0$，下一阶项消失。事实上在足够小的预算下该模型的期望增量精确等于 $\sigma\sqrt{2\epsilon}$：令 $z_i=1+\sqrt{2\epsilon}\,y_i/\sigma$，所有权重均非负当 $\epsilon$ 充分小，且归一、散度和期望都可直接核对。由 Cauchy 不等式，任一可行权的期望增量 $\sum p_i y_i(z_i-1)$ 不超过 $\sigma\sqrt{2\epsilon}$，故该候选确为最优。

一般散度的 $A$ 越大，同一小预算允许的一阶相对概率变动越小；对具有相同 $A$ 的两个散度，首项相同，但 $B$ 不同仍可通过 $\epsilon$ 项给出区别。即使 $B\ne0$，若参考读数的中心三阶矩恰为零，二阶期望式中的该修正项依然会消失。这里的三阶矩是读数分布的偏斜量，不是概率扰动自身的矩。

## 习题

<div data-mb-exercise="ch27-ex01">

**27.1　对称二情景的首项。** 设 $p=(1/2,1/2)$、读数 $(0,2)$。计算 $\bar l,\sigma^2,M_3$，分别写出相对熵与半平方散度的小预算二阶期望展开。

</div>

<div data-mb-exercise="ch27-ex02">

**27.2　偏斜分布的下一个修正。** 给 $p=(3/4,1/4)$、读数 $(0,4)$，计算 $\bar l,\sigma^2,M_3$，给出相对熵模型的 (27.5) 展开及预算的一阶系数。

</div>

<div data-mb-exercise="ch27-ex03">

**27.3　改变平方散度的单位。** 取 $\varphi(z)=a(z-1)^2/2$，$a>0$，求 (27.5) 的主项。直接构造足够小预算下达到这一值的非负权向量，说明其精确性。

</div>

<div data-mb-exercise="ch27-ex04">

**27.4　核对乘子归一修正。** 对相对熵模型，以同一 $y_i,\sigma^2$，将 $z_i(t)=e^{ty_i}/\mathbb E_p e^{ty}$ 展开至二阶，并与 (27.4) 比较。

</div>

<div data-mb-exercise="ch27-ex05">

**27.5　退化二阶曲率的反例。** 对 $\varphi(z)=(z-1)^4$、$p=(1/2,1/2)$、读数 $(0,2)$，直接求 $0<\epsilon<1$ 时的最坏期望，说明平方根尺度为何在 $A=0$ 时失效。

</div>

[查看本章题解](SOLUTIONS.md#第二十七章)
