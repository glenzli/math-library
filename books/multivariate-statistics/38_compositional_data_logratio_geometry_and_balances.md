# 第三十八章　只知道各部分占比时，距离为什么要从比值定义

两份沉积物样本分别记录三种矿物的质量。第一份是 20、30、50 克，第二份是 40、30、50 克。把总量归一到一，第二和第三种的占比都下降了，虽然二者的质量并没有变，彼此比值也丝毫未动。如果研究的是组成而不是总量，变化应归到哪一类？下面用对数比值给出一套精确定义。它不仅能去掉总量，还使正的组成向量可以按通常的欧氏方法算距离、均值与投影。

## 38.1 闭合、比值与去掉共同的对数平移

对逐项为正的向量 $a\in(0,\infty)^d$，记闭合为
$$
 \mathcal C(a)=a/\sum_{i=1}^d a_i .
$$
像空间是开单纯形 $\mathcal S_d^\circ=\{x:x_i>0,\ \sum_i x_i=1\}$。任何整体倍数都被闭合忘掉，且 $a,b$ 闭合相同恰当且仅当所有成分比值相同。若总量本身也是研究对象，应另行保留 $\sum_i a_i$；闭合不是无损压缩整份测量。

令 $P=I_d-\mathbf 1\mathbf 1^\top/d$ 为正交投影到 $U=\{v:\sum_i v_i=0\}$，定义中心化对数比值
$$
 \operatorname{clr}(x)=P\log x,
 \qquad \log x=(\log x_1,\ldots,\log x_d)^\top .
 \tag{38.1}
$$
因为 $\log(\mathcal C(a))$ 与 $\log a$ 相差一个公共平移，$\operatorname{clr}(\mathcal C(a))=P\log a$。反过来，若 $v\in U$，则 $\operatorname{clr}(\mathcal C(e^v))=v$。由此 $\operatorname{clr}$ 是从开单纯形到零和子空间的一一对应。注意逐分量对数本身并不总和为零；减去其均值这一步才去掉了共同尺度。

## 38.2 由全部比值定义的距离

设 $u_i=\log x_i-\log y_i$，记 $\bar u=d^{-1}\sum_i u_i$。定义
$$
 d_A(x,y)^2
 =\|\operatorname{clr}(x)-\operatorname{clr}(y)\|_2^2
 =\sum_i(u_i-\bar u)^2
 =\frac1d\sum_{i<j}(u_i-u_j)^2 .
 \tag{38.2}
$$
最后一个等号由展开 $\sum_{i<j}(u_i-u_j)^2=d\sum_i u_i^2-(\sum_i u_i)^2$ 得出，而 $u_i-u_j$ 正是两样本的第 $i$ 对第 $j$ 个成分对数比之差。这是一个距离，因为它来自一一对应后的欧氏距离。共同以某组正倍数逐成分重标这两个样本、再各自闭合，会给二者的 $\operatorname{clr}$ 同时加上同一个零和向量，距离不变。

若只研究成分子集 $S$（至少两项），取原来这几项并重新闭合。子组成距离的平方是 $\sum_{i\in S}(u_i-\bar u_S)^2$，因为闭合只带来共同平移。子集上的常数最小二乘中心为 $\bar u_S$，所以
$$
 \sum_{i\in S}(u_i-\bar u_S)^2
 \le\sum_{i\in S}(u_i-\bar u)^2
 \le\sum_{i=1}^d(u_i-\bar u)^2 .
$$
选子组成不可能增大这个约定下的距离，但可能把原来存在的差异完全抹去。例如删去上面唯一加量的第一种矿物，第二、第三种构成的子组成就相同。

## 38.3 给零和空间一套独立坐标

选 $d\times(d-1)$ 矩阵 $H$，其列是 $U$ 的一组正交单位基，即 $H^\top H=I_{d-1}$，且 $HH^\top=P$。等距对数比值坐标为
$$
 z=H^\top\log x,\qquad x=\mathcal C(e^{Hz}).
 \tag{38.3}
$$
因为 $H^\top\mathbf1=0$，两式互反；由正交性，$d_A(x,y)=\|z(x)-z(y)\|_2$。若改用 $H'=HO$，其中 $O$ 为正交矩阵，坐标变成 $O^\top z$，距离不变。用 $d$ 个 $\operatorname{clr}$ 坐标直接做协方差分析时，由于其总和恒为零，协方差必有一个零方向；用 $d-1$ 个独立坐标避免了这个必然的约束。

若 $d\ge2$、$n>d-1$，且各观测的等距对数比值坐标独立同服从协方差正定的高斯分布，就可在这些坐标中用普通 Hotelling 检验。因为 $\operatorname{clr}(x)=Hz$，两套样本协方差满足 $S_{\operatorname{clr}}=HS_zH^\top$，且 $S_{\operatorname{clr}}^+=HS_z^{-1}H^\top$。对数比值均值的候选也按 $\mu_{\operatorname{clr}}=H\mu_z$ 转换，所以两套坐标中的统计量相等。保留全部中心化坐标时，这正是[第五章 §5.4](05_hotelling_and_confidence_ellipsoids.md)的支持内检验。

例如 $d=3$ 时可令两列分别为
$$
 h_1=(1,-1,0)^\top/\sqrt2,\qquad
 h_2=(1,1,-2)^\top/\sqrt6 .
 \tag{38.4}
$$
第一个坐标比较第 1、2 项，第二个比较前两项的几何均值和第 3 项。这样的坐标是为某个比值问题选择的，而不必挑一个成分作通用分母。

## 38.4 组成的中心及零的边界

对样本 $x^{(1)},\ldots,x^{(n)}$，使 $\sum_kd_A(x,x^{(k)})^2$ 最小的点，在（38.3）坐标里是样本算术均值，故在原空间里是
$$
 \widehat x=\mathcal C\!\left(\left[\left(\prod_{k=1}^n x^{(k)}_i\right)^{1/n}\right]_{i=1}^d\right) .
 \tag{38.5}
$$
这里对每项跨样本取几何均值，然后将整个向量闭合。这不是对任意分析都应优先用几何均值，而是这里的平方损失由对数比值决定。

零分量不属于这一坐标空间。若 $x_i\to0$ 而某个 $x_j$ 保持为正，则 $\log(x_i/x_j)\to-\infty$；按（38.2），到任何固定正组成的距离发散。观测到零可能是结构上不出现、计数采样没抽到，也可能是低于检测门槛；三者不应靠偷偷取同一个小数代替。下一章把“真实构成为正但样本计数为零”的问题单独拿出来看。

## 习题

<div data-mb-exercise="ch38-ex01">

**练习 38.1。** 令 $x=\mathcal C(2,3,5)$、$y=\mathcal C(4,3,5)$，求 $d_A(x,y)^2$。若只保留第 2、3 项，两个子组成的距离是多少？

</div>

<div data-mb-exercise="ch38-ex02">

**练习 38.2。** 用（38.4）的坐标计算 $x=\mathcal C(4,1,2)$ 与 $y=\mathcal C(1,4,2)$ 的 $z$，再求二者距离。

</div>

<div data-mb-exercise="ch38-ex03">

**练习 38.3。** 求练习 38.2 两样本的组成中心。将其与成分占比直接取算术平均比较；在本题里两者相同吗？

</div>

<div data-mb-exercise="ch38-ex04">

**练习 38.4。** 推导全组成距离平方减去子组成距离平方的精确表达式，并给一个真子集保留了全部距离的例子。

</div>

<div data-mb-exercise="ch38-ex05">

**练习 38.5。** 取 $x_\varepsilon=\mathcal C(\varepsilon,1,1)$ 和 $y=(1/3,1/3,1/3)$。计算距离关于 $\varepsilon$ 的精确式，解释它在 $\varepsilon\downarrow0$ 时的行为。

</div>
