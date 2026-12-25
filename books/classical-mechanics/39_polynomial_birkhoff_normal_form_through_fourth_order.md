# 第三十九章　平衡点附近如何把 Hamilton 多项式整理到四次正规形

上一章从作用量–角坐标中的有限 Fourier 扰动得到一阶正则平均。当系统在椭圆型平衡点附近时，作用量–角变量在某些作用量趋于零时未必是光滑坐标；此时可以直接用 Cartesian 正则坐标的齐次多项式来整理 Hamilton 函数。我们本章用复正则变量对 Poisson 括号中的线性同调算子作对角化，在有限阶内构造 Birkhoff 正规形，从而准确说明三次项消去后如何留下一个新的四次项，以及哪些四次共振单项式无法消去。只做有限四阶，不把形式正规形的存在误写成无穷级数收敛或推广到所有平衡点。

## 39.1　复坐标中的同调算子

取实正则坐标 $(q,p)\in\mathbb R^{2d}$，Poisson 括号约定
$$
 \{F,G\}=\sum_{j=1}^d
        \left(\partial_{q_j}F\partial_{p_j}G
                    -\partial_{p_j}F\partial_{q_j}G\right).
$$
对正频率 $\omega_j>0$，考察近平衡 Hamilton 函数的展开
$$
 H=H_2+H_3+H_4+O(|(q,p)|^5),\qquad
 H_2=\tfrac12\sum_j\omega_j(q_j^2+p_j^2).
 \tag{39.1}
$$
设 $H$ 光滑（例如 $C^\infty$），$H_k$ 是实 $k$ 次齐次多项式，已经减去常数项且平衡点原点使一次项为零。令
$$
 z_j=\frac{q_j+ip_j}{\sqrt2},\qquad
 \bar z_j=\frac{q_j-ip_j}{\sqrt2}.
$$
这是写实多项式的一种复变量记号，而非将两个共轭变量作为独立物理自由度。代数上有
$\{z_j,\bar z_k\}=-i\delta_{jk}$，$H_2=\sum_j\omega_j z_j\bar z_j$，故
$\{H_2,z_j\}=i\omega_jz_j$、$\{H_2,\bar z_j\}=-i\omega_j\bar z_j$。

对多重指标 $\alpha,\gamma\in\mathbb N_0^d$，记 $M_{\alpha\gamma}=z^\alpha\bar z^\gamma$，总次数 $|\alpha|+|\gamma|$。Leibniz 法则给
$$
 \{H_2,M_{\alpha\gamma}\}
  =i[(\alpha-\gamma)\cdot\omega]M_{\alpha\gamma}.
 \tag{39.2}
$$
因此同调算子 $G\mapsto\{H_2,G\}$ 在每个齐次多项式空间上都对角化。若 $\Delta_{\alpha\gamma}=(\alpha-\gamma)\cdot\omega=0$，称该单项式共振；否则非共振。记 $\mathcal P_{\rm res}$ 为按 (39.2) 在单项式展开中保留所有共振项的线性投影。

**命题 39.1（齐次同调方程）。** 对任意实 $k$ 次齐次多项式 $F=\sum f_{\alpha\gamma}M_{\alpha\gamma}$，方程
$$
 F+\{H_2,S\}=\mathcal P_{\rm res}F
 \tag{39.3}
$$
具有实齐次多项式解 $S$，可以取非共振系数 $s_{\alpha\gamma}=-f_{\alpha\gamma}/(i\Delta_{\alpha\gamma})$、共振系数零。共振分量不能使用这个算子消去。

**证明。** 按 (39.2) 逐项代入即可。实多项式系数满足 $f_{\gamma\alpha}=\overline{f_{\alpha\gamma}}$，而 $\Delta_{\gamma\alpha}=-\Delta_{\alpha\gamma}$，故给出的 $s$ 保留同一实值系数对称性。对共振项，括号贡献恰为零，所以任何 $S$ 都不能通过 (39.3) 的左侧括号改变 $F$ 的共振系数。证毕。

因为只考虑固定次数，涉及的非零除数集合有限；即使某些频率是 Liouville 型，有限阶公式本身仍有定义（但常数可能很大）。这与第三十七章无穷多 Fourier 模态的统一小除数问题不同。

## 39.2　三次消去时怎样正确计算四次新增量

若实多项式 $S_k$ 为 $k$ 次齐次（$k\ge3$），设 $\Phi_{S_k}$ 是它的时间一 Hamilton 流在原点附近的局部映射。其向量场为 $O(|(q,p)|^{k-1})$，所以充分靠近原点时短时间流存在并为近恒等辛映射；特别地在固定单位时间段的轨迹仍保持 $O(|(q,p)|)$。Poisson 括号对齐次多项式的总次数满足 $\deg\{F_l,S_k\}=l+k-2$（若恒零可忽略）。因此在次数四之前可用有限次 Lie 展开：
$$
 H\circ\Phi_{S_3}
 =H_2+[H_3+\{H_2,S_3\}]
 +[H_4+\{H_3,S_3\}+\tfrac12\{\{H_2,S_3\},S_3\}]
 +O(|(q,p)|^5).
 \tag{39.4}
$$
严格地说，对 $H_2$ 沿辅助流作二次带积分余项 Taylor 展开，第三重括号次数五；对 $H_3$ 作一次展开，二重括号次数五；$H_4$ 沿流变化从五次开始。原有五次余项沿近恒等流仍是五次余项。这验证了次数计数与实际局部流的关系，而非只在形式符号中改写。

**定理 39.2（四阶正规形，无三次共振的情形）。** 假设三次单项式中没有共振（所有 $|\alpha|+|\gamma|=3$ 都有 $\Delta_{\alpha\gamma}\ne0$）。则存在以三、四次齐次 Hamilton 流生成的局部正则变换，使新 Hamilton 函数为
$$
 \widehat H=H_2+Q_4+O(|(q,p)|^5),\qquad
 Q_4=\mathcal P_{\rm res}\left(H_4+\tfrac12\{H_3,S_3\}\right),
 \tag{39.5}
$$
其中 $S_3$ 由命题39.1 取 $F=H_3$ 决定。若还假定四次共振全是 $\alpha=\gamma$，则 $Q_4$ 是作用量 $I_j=z_j\bar z_j=(q_j^2+p_j^2)/2$ 的二次齐次多项式。

**证明。** 用命题39.1 取实 $S_3$，使 $\{H_2,S_3\}=-H_3$。代入 (39.4)，三次项全消去，四次项恰为 $F_4=H_4+\frac12\{H_3,S_3\}$（注意系数一半，不是把 $\{H_3,S_3\}$ 整项直接加进来）。再对 $F_4$ 应用同一命题取四次 $S_4$，使 $F_4+\{H_2,S_4\}=\mathcal P_{\rm res}F_4$。用其时间一流变换已经变换过的 Hamilton 函数时，只新增四次贡献 $\{H_2,S_4\}$，其余括号或余项次数至少五，因此得到 (39.5)。若四次共振全由 $\alpha=\gamma$ 给出，则 $z^\alpha\bar z^\alpha=\prod I_j^{\alpha_j}$，总次数四迫使 $\sum\alpha_j=2$，得最后陈述。证毕。

若频率有三次共振，(39.4) 仍有效，但必须保留非零的三次共振项，四次新增项也应使用完整公式 (39.4)；此时不能直接套用 (39.5) 的简写。

## 39.3　一个自由度的三次势怎样进入频率修正

**例题 39.3（一个归一化振子）。** 取
$$
 H=\frac\omega2(q^2+p^2)+a q^3+b q^4+O(|(q,p)|^5),
 \qquad \omega>0 .
$$
只有一个频率，故无三次共振，四次共振仅有 $I^2$。在计算齐次项时可在 $I>0$ 使用 $q=\sqrt{2I}\cos\theta,\ p=-\sqrt{2I}\sin\theta$；与上述 Poisson 约定相容，$\{\theta,I\}=1$。记 $F(\theta)=2\sqrt2\,a\cos^3\theta$，则 $H_3=I^{3/2}F(\theta)$，且 $F$ 零均值。取 $S_3=I^{3/2}G(\theta)$、$G'=F/\omega$（零均值周期原函数），有 $\{H_2,S_3\}=-H_3$。$I^{3/2}G$ 其实是三次齐次多项式（仅有第一、第三谐波乘 $I^{3/2}$），延拓到原点没有问题。

作用量–角括号给
$\{H_3,S_3\}=\frac32 I^2(F'G-FG')$。取角平均，周期分部积分得 $\langle F'G\rangle=-\langle FG'\rangle$，故其平均为 $-3I^2\langle F^2\rangle/\omega$。由 $\langle\cos^6\theta\rangle=5/16$，
$\langle F^2\rangle=5a^2/2$。四次原势项平均为 $\langle b(2I)^2\cos^4\theta\rangle=3b I^2/2$（$\langle\cos^4\theta\rangle=3/8$）。代入 (39.5)，正规形为
$$
 \widehat H=\omega I+
           \left(\frac{3b}{2}-\frac{15a^2}{4\omega}\right) I^2
              +O(|(q,p)|^5).
 \tag{39.6}
$$
这里的平均等于 (39.2) 所定义的共振投影，因为每个非共振单项式在共同匀速角转动中有非零谐波。这也说明即使原 Hamilton 函数只含三次非线性势项，四次正规形仍可出现非零修正。其系数取决于这里已归一化的正则变量约定，不能直接当作不同质量或弹簧常数坐标下的同一数值。

## 习题

<div data-mb-exercise="ch39-ex01">

**练习 39.1。** 从实正则 Poisson 括号直接验证 $\{z_j,\bar z_k\}=-i\delta_{jk}$ 及 (39.2)。

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2。** 取 $d=2,\omega=(1,2)$。在三次单项式中判断 $z_1^2\bar z_2$、$z_1z_2\bar z_2$ 是否共振。说明为什么该频率不满足定理39.2 的假设。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3。** 若 $d=2$ 且 $\omega_1/\omega_2$ 无理，证明全部共振单项式必须有 $\alpha=\gamma$；列出全部四次共振单项式的作用量形式。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4。** 从 (39.4) 出发对无三次共振的情形同时代入 $\{H_2,S_3\}=-H_3$，独立推导新的四次项为何是 $H_4+\frac12\{H_3,S_3\}$。

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5。** 对例题39.3 取 $b=0$，用 $\cos^3\theta=(3\cos\theta+\cos3\theta)/4$ 显式求 $G(\theta)$，再计算 $\langle\{H_3,S_3\}\rangle$，核对 (39.6) 的三次势贡献。

</div>
