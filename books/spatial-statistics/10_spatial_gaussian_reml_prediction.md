# 第十章　不要让已经拟合的趋势替你低估空间波动

这一批站点的读数从西到东逐渐升高。若用一条直线描述趋势，剩下的小起伏才是协方差模型要解释的对象。但拟合趋势已经用掉了几项信息：把残差当成和原读数一样多的独立方向，会把波动估小。这一章比较直接拿全数据拟合高斯似然，和先沿能消去趋势的方向取对比再拟合；最后把少掉的自由度带进预测区间，说明在哪些条件下这个区间具有精确的覆盖率。

## 10.1 在给定协方差形状时先解趋势

设空间观测向量 $Y\in\mathbb R^n$ 满足
$$
Y\sim N_n(F\beta,\sigma^2 R_\theta),\qquad \sigma^2>0.
$$
已知趋势设计矩阵 $F\in\mathbb R^{n\times p}$ 满列秩，$1\le p<n$，参数 $\beta\in\mathbb R^p$ 未知。形状矩阵 $R_\theta$ 对称正定；依情况可固定已知，或在某个候选族内调 $\theta$。在固定 $\theta$ 时简写 $R=R_\theta$，设
$$
G=F^{\mathsf T}R^{-1}F,\quad
\widehat\beta=G^{-1}F^{\mathsf T}R^{-1}Y,\quad
S=(Y-F\widehat\beta)^{\mathsf T}R^{-1}(Y-F\widehat\beta).
$$

**命题 10.1（全似然的形状剖面与尺度）。** 对固定形状，$\widehat\beta$ 是最大似然的趋势估计；在 $S>0$ 时，尺度的最大似然估计是 $S/n$。若还要比较 $\theta$，对其最小化的剖面目标（略去与 $\theta$ 无关的项）为
$$
\log\det R_\theta+n\log(S_\theta/n).
\tag{10.1}
$$

**证明。** 两倍负对数似然的有效部分为
$$
n\log\sigma^2+\log\det R+\frac{(Y-F\beta)^{\mathsf T}R^{-1}(Y-F\beta)}{\sigma^2}.
$$
$G$ 正定。展开末项给出 $S+(\beta-\widehat\beta)^{\mathsf T}G(\beta-\widehat\beta)$，中间的交叉项由广义最小二乘正规方程消失。故固定 $\sigma^2,R$ 时在 $\widehat\beta$ 最小。再将 $\sigma^2$ 视为正实变元，函数 $n\log\sigma^2+S/\sigma^2$ 的导数在 $S/n$ 处由负转正，得到尺度估计及其剖面。若 $S=0$，将尺度送到零可使似然无上界；在本章所设正定的真模型且 $p<n$ 时，$Y$ 恰落在 $\operatorname{ran}F$ 的事件概率为零。

## 10.2 先用误差对比消掉未知趋势

取 $K\in\mathbb R^{n\times(n-p)}$，其列是在原尺度下 $\operatorname{ran}F$ 的正交补的一组正交归一基。所以 $K^{\mathsf T}F=0$、$K^{\mathsf T}K=I_{n-p}$。向量 $K^{\mathsf T}Y$ 称为**误差对比**：它的均值在任何 $\beta$ 下都为零。基的选择只会让对比向量作一次正交变换，不改变其似然关于模型参数的比较。以这个对比向量的密度作为似然，称为**限制最大似然**，简称 REML。

**引理 10.2（对比的二次型与行列式）。** 令 $D=K^{\mathsf T}RK$，则
$$
S=(K^{\mathsf T}Y)^{\mathsf T}D^{-1}(K^{\mathsf T}Y),\qquad
\det D=\frac{\det R\,\det G}{\det(F^{\mathsf T}F)} .
\tag{10.2}
$$

**证明。** 先写 $S=Y^{\mathsf T}P_RY$，其中 $P_R=R^{-1}-R^{-1}FG^{-1}F^{\mathsf T}R^{-1}$。它对称且 $P_RF=0$，故值域在 $K$ 张成的空间，可以写为 $P_R=K B K^{\mathsf T}$。又由 $F^{\mathsf T}K=0$，
$$
P_R R K=K-R^{-1}FG^{-1}F^{\mathsf T}K=K,
$$
所以 $BD=I$，即 $B=D^{-1}$，给出第一式。

对第二式，取 $U=F(F^{\mathsf T}F)^{-1/2}$，使 $[U,K]$ 为正交矩阵。在此基下，$R$ 的右下块为 $D$。把其余块记为 $A_0,B_0,B_0^{\mathsf T}$，对分块矩阵作消元，得到 $\det R=\det D\,\det(A_0-B_0D^{-1}B_0^{\mathsf T})$。同样的分块消元给出逆矩阵的左上块为该 Schur 补的逆，而这个逆矩阵块就是 $U^{\mathsf T}R^{-1}U$。取行列式并代入 $U$，得到第二式。

**定理 10.3（REML 尺度、自由度与剖面）。** 令 $\nu=n-p$。固定正确的 $R_\theta$ 时，
$$
\widehat\sigma_{\rm REML}^2=S/\nu,\qquad S/\sigma^2\sim\chi^2_\nu ,
\tag{10.3}
$$
因而 REML 尺度估计无偏，而全似然尺度估计的期望是 $(\nu/n)\sigma^2$。若还要比较不同的 $\theta$，限制似然的剖面最小化目标为
$$
\log\det R_\theta+\log\det(F^{\mathsf T}R_\theta^{-1}F)
+\nu\log(S_\theta/\nu),
\tag{10.4}
$$
略去了与 $\theta$ 无关的常数。

**证明。** $K^{\mathsf T}Y$ 的分布为 $N_\nu(0,\sigma^2D)$。白化以后 $\sigma^{-1}D^{-1/2}K^{\mathsf T}Y$ 的各坐标独立标准正态；平方和由式（10.2）恰是 $S/\sigma^2$，所以是 $\chi^2_\nu$。对对比的似然应用命题 10.1 中对尺度的同样的一维最小化，维数由 $n$ 换成 $\nu$，得到 $S/\nu$；最后按式（10.2）换写 $\log\det D$，就得到剖面式。无偏性只在形状固定且正确时已经证明；从同一份数据先估 $\theta$ 再插入所得的 $S_\theta$，不再等同于此处固定矩阵下的卡方变量。

## 10.3 尺度未知，但仍能给一个精确预测区间

设要预测的真目标值 $T$ 与 $Y$ 联合高斯，满足
$$
\mathbb ET=f_0^{\mathsf T}\beta,\quad
\operatorname{Cov}(Y,T)=\sigma^2 r,\quad
\operatorname{Var}(T)=\sigma^2 r_0 .
$$
本节假设 $R,r,r_0$ 都已知（只差尺度 $\sigma^2$），且这些块确实可组成半正定的联合协方差。定义
$$
d=f_0-F^{\mathsf T}R^{-1}r,\quad
\widehat T=r^{\mathsf T}R^{-1}Y+d^{\mathsf T}\widehat\beta,\quad
v_\star=r_0-r^{\mathsf T}R^{-1}r+d^{\mathsf T}G^{-1}d .
$$

**定理 10.4（固定形状下的 Student 预测枢轴）。** 若 $v_\star>0$，则
$$
\frac{T-\widehat T}{\widehat\sigma_{\rm REML}\sqrt{v_\star}}
\sim t_\nu,\qquad \nu=n-p .
\tag{10.5}
$$
因此用 $t_\nu$ 的 $1-\delta/2$ 分位数 $q$ 得到
$\widehat T\pm q\,\widehat\sigma_{\rm REML}\sqrt{v_\star}$，
它对 $(Y,T)$ 的联合重复抽样具有恰为 $1-\delta$ 的覆盖率。

**证明。** 先把已知趋势时的最佳线性项减掉，令
$$
E_0=T-f_0^{\mathsf T}\beta-r^{\mathsf T}R^{-1}(Y-F\beta).
$$
它是中心高斯，对 $Y$ 的交叉协方差为零，故与 $Y$ 独立，方差为 $\sigma^2(r_0-r^{\mathsf T}R^{-1}r)$。而
$$
T-\widehat T=E_0-d^{\mathsf T}(\widehat\beta-\beta).
$$
由 $\operatorname{Cov}(\widehat\beta)=\sigma^2G^{-1}$ 及独立性，上式是方差 $\sigma^2v_\star$ 的中心高斯。更重要的是
$$
\operatorname{Cov}(\widehat\beta,K^{\mathsf T}Y)
=\sigma^2G^{-1}F^{\mathsf T}K=0,
$$
所以在联合高斯条件下，$\widehat\beta$ 与误差对比独立；$E_0$ 也与全部 $Y$ 独立。于是预测误差与 $S$ 独立。用式（10.3）将分母写成独立的 $\sqrt{\chi^2_\nu/\nu}$ 乘上 $\sigma\sqrt{v_\star}$，即得 Student 分布。这里是联合重复抽样的覆盖率，不是在任意固定读数 $Y=y$ 后再另作条件概率保证。

如果 $R_\theta$、$r$ 或 $r_0$ 也用同一份数据拟合，定理证明中的正态与卡方的独立结构不再自动成立。插入拟合值仍可形成实用近似，但应与式（10.5）的精确区间分开报告。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 取 $F=\mathbf1$、$R=I_4$、观测 $y=(1,2,3,4)^{\mathsf T}$。求 $\widehat\beta,S$、最大似然与 REML 的方差估计。给出 REML 尺度上所用的卡方自由度。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 两站的未知均值相同，$R_\rho=\begin{pmatrix}1&\rho\\\rho&1\end{pmatrix}$，$|\rho|<1$，$\sigma^2$ 未知。取正交对比 $K=(1,-1)^{\mathsf T}/\sqrt2$，求其方差，并证明在观测差非零时，剖面 REML 不能只凭这个差区分不同的 $\rho$。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 取 $F=\mathbf1$、$R=\operatorname{diag}(1,2,4)$、$y=(1,3,5)^{\mathsf T}$。求广义最小二乘的 $\widehat\beta,S$ 与两个尺度估计。再用 $K$ 的两列 $(1,-1,0)^{\mathsf T}/\sqrt2$、$(1,1,-2)^{\mathsf T}/\sqrt6$，核对式（10.2）的行列式公式。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** $n$ 个观察值独立同分布为 $\mathcal N(\beta,\sigma^2)$，目标 $T$ 是一个独立的新观察值。把它写成本章的联合模型，导出预测值和 $t$ 区间的标准误，并解释标准误为何不只是样本均值的误差。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 两站观测 $y=(2,4)^{\mathsf T}$，$F=(1,1)^{\mathsf T}$、$R=I_2$。目标满足 $f_0=1,r=(1/2,0)^{\mathsf T},r_0=1$。求预测值、$v_\star$ 及用 REML 的预测标准误。若 $r$ 也是从这两个观测拟合的，还能按同一个证明给出精确 Student 枢轴吗？

</div>
