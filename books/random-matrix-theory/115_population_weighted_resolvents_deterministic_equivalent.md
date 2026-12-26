# 第一百一十五章　总体方向的加权预解式：确定性等价与谱带内的方向份额

前两章建立了一般总体协方差、包括非高斯样本的整体样本谱极限。整体谱只回答有多少特征值落在某个区间，却不能直接回答这些样本特征向量主要落在哪些总体特征子空间内。为此，本章研究带确定权重的预解式迹，利用独立列和二次型浓缩构造其确定性等价。再将其解释为加权谱测度，可以精确估计总体方向对某一连续样本谱带的平均贡献。

## 115.1　留一列的共同标量

使用第一百一十四章的模型与假设。固定 $s>0$，将归一化数据列写为 $w_1,\ldots,w_n$，于是 $S=\sum_jw_jw_j^*$。记
$$
R=(S+sI)^{-1},\qquad
R_j=(S-w_jw_j^*+sI)^{-1},\qquad q_j=w_j^*R_jw_j .
$$
设确定标量
$$
d_n=\frac1n\mathbb E\operatorname{Tr}(\Sigma_p R)\ge0.
$$
这里 $d_n\le(p/n)M/s$，有统一上界，且不是一般等于 $\gamma m_\nu(-s)$，因为其迹中额外带了总体权重。

**引理 115.1（留一列二次型的共同近似）。** 对所有 $j$，一致有
$$
\mathbb E|q_j-d_n|=O(n^{-1/2}).
\tag{115.1}
$$

**证明。** 由 (114.2) 条件于独立的 $R_j$，$\mathbb E|q_j-(1/n)\operatorname{Tr}\Sigma_p R_j|\le C n^{-1/2}$。Sherman–Morrison 给 $R_j-R$ 非负，且由 (114.4) 其迹至多 $1/s$。因为 $\|\Sigma_p\|\le M$，
$$
\left|\frac1n\operatorname{Tr}\Sigma_p(R_j-R)\right|\le\frac M{ns}.
$$
最后，$T_n=(1/n)\operatorname{Tr}\Sigma_p R$ 是实函数，任意替换一列导致变化至多 $2M/(ns)$：向同一背景添加两个不同列时，$R_j-R$ 的非负迹分别至多 $1/s$，迹乘总体权重的变化由相同界控制，加上三角不等式即得。应用引理 114.3 同样的有界差异证明，
$$
\mathbb P(|T_n-d_n|>\varepsilon)
\le2\exp(-c n\varepsilon^2)
$$
其中 $c>0$ 只依赖 $M,s$（若 $M=0$，此函数恒零，直接成立）。对尾概率积分可得 $\mathbb E|T_n-d_n|\le C'n^{-1/2}$。将三项误差相加得到 (115.1)。证毕。

## 115.2　任意有界确定测试矩阵的确定性等价

**定理 115.2（归一化加权迹的确定性等价）。** 对任意确定矩阵族 $D_p$，只要求 $\sup_p\|D_p\|<\infty$，有
$$
\operatorname{tr}_p D_p R-
\operatorname{tr}_p D_p\left(sI+\frac{\Sigma_p}{1+d_n}\right)^{-1}
\longrightarrow0
\tag{115.2}
$$
几乎必然成立，且两项的期望之差为 $O(n^{-1/2})$。这里 $D_p$ 不必与总体协方差交换，收敛结论只针对归一化迹，不是两个矩阵的算子范数之差。

**证明。** 由 $I=sR+SR$ 与秩一公式 $w_j^*R=w_j^*R_j/(1+q_j)$，对任意确定有界矩阵 $C_p$ 取归一化迹并期待：
$$
\operatorname{tr}_p C_p=s\operatorname{tr}_p(C_p\mathbb E R)
+\frac1p\sum_{j=1}^n\mathbb E\frac{w_j^*R_j C_p w_j}{1+q_j}.
\tag{115.3}
$$
条件于 $R_j$，由 (114.2) 一般复矩阵形式及 $\|R_j C_p\|\le\|C_p\|/s$，令 $b_j=(1/n)\operatorname{Tr}(\Sigma_p R_j C_p)$，则
$$
\mathbb E|w_j^*R_jC_p w_j-b_j|=O(n^{-1/2}),\quad
|b_j|\le (p/n)M\|C_p\|/s .
$$
由于 $q_j,d_n\ge0$，给定两个分母仍恒大于等于一，故
$$
\mathbb E\left|\frac{w_j^*R_jC_p w_j}{1+q_j}
-\frac{b_j}{1+d_n}\right|
\le \mathbb E|w_j^*R_jC_p w_j-b_j|
+\mathbb E(|b_j||q_j-d_n|)=O(n^{-1/2})
$$
由引理 115.1 得到，误差一致于范数有界的 $C_p$。进一步将 $R_j$ 换回 $R$，由于 $R_j-R$ 非负且迹至多 $1/s$，
$$
|\operatorname{Tr}\Sigma_p(R_j-R)C_p|
=|\operatorname{Tr}(C_p\Sigma_p)(R_j-R)|
\le M\|C_p\|/s .
$$
最后一项在每列分子中的误差为 $O(n^{-1})$。因此 (115.3) 中求和除以 $p$ 后，
$$
\operatorname{tr}_p C_p
=\operatorname{tr}_p\left[C_p\left(sI+\frac{\Sigma_p}{1+d_n}\right)\mathbb E R\right]
+O(n^{-1/2}).
$$
令 $T=(sI+\Sigma_p/(1+d_n))^{-1}$，它确定且 $\|T\|\le1/s$；给定任意测试 $D_p$ 取 $C_p=D_pT$，仍满足所需统一范数界，而且 $C_p(sI+\Sigma_p/(1+d_n))=D_p$。故
$$
\operatorname{tr}_p D_p(\mathbb E R-T)=O(n^{-1/2}).
$$
这是期望版的 (115.2)。

最后对随机加权迹 $\operatorname{tr}_p D_pR$，替换任一列造成的复值差绝对值不超过 $2\|D_p\|/(ps)$，理由为先去掉该列再应用非负预解式差的迹界。对实部与虚部分别使用有界差异指数浓缩及 Borel–Cantelli，二者与各自期望的差几乎必然趋零。因此得到 (115.2) 的几乎必然形式。证毕。

## 115.3　识别等价矩阵中的标量

**定理 115.3（总体谱的加权负轴迹极限）。** 对任意连续函数 $f:[0,M]\to\mathbb C$，有
$$
\lim_n\operatorname{tr}_p f(\Sigma_p)(S+sI)^{-1}
=\int\frac{f(x)}{s(1+x v_s)}\,dH(x)\quad\text{几乎必然},
\tag{115.4}
$$
其中 $v_s>0$ 为伴随 Stieltjes 变换 $v(-s)=\int(x+s)^{-1}d\underline\nu(x)$，等价地它是
$$
1-sv_s=\gamma\int\frac{xv_s}{1+xv_s}dH(x)
\tag{115.5}
$$
在 $(0,1/s]$ 的唯一解。

**证明。** 将定理 115.2 在期望形式应用于 $D_p=\Sigma_p$，乘以 $p/n$ 得
$$
d_n-\frac pn\int\frac{x}{s+x/(1+d_n)}dH_p(x)
=O(n^{-1/2}),
$$
其中 $H_p$ 为总体经验谱。$d_n$ 统一有界，取任意收敛子列 $d_n\to d\ge0$。被积函数关于 $x\in[0,M]$ 与有界非负 $d$ 连续，故沿子列一致收敛；由 $H_p$ 弱收敛知
$$
d=\gamma\int\frac{x}{s+x/(1+d)}dH(x).
$$
设 $v=1/[s(1+d)]\in(0,1/s]$，上式等价于 $d=\gamma/s\int x/(1+xv)dH$，从而 $1/v=s+\gamma\int x/(1+xv)dH$，正是 (115.5)。该方程左侧关于 $v$ 从一严格递减至零，右侧从零连续不减到非负值。因此在 $(0,1/s]$ 恰有一个解（若 $H=\delta_0$，恰好为 $1/s$）。上一章的伴随方程 (112.5) 在 $z=-s$ 取边界值后就是该方程，所以真实伴随变换给出了这个唯一 $v_s$。每个 $d_n$ 子列极限都相同，故 $1/[s(1+d_n)]\to v_s$，不再只依赖某个子列。最后取 $D_p=f(\Sigma_p)$，由其范数不超过 $\sup|f|$、(115.2) 及总体谱的弱收敛得到 (115.4)。证毕。

该等价公式表明，虽然有限样本预解式一般不与总体矩阵交换，但所有这些归一化总体方向测试可以由一个总体矩阵函数的迹精确逼近。若需要某个确定单位向量的预解式或矩阵条目层面的误差，则不能简单以这个迹结果替代。

## 115.4　从加权迹读谱带中的总体方向份额

进一步设总体谱为有限原子 $H=\sum_{j=0}^d w_j\delta_{a_j}$，$a_0=0$ 可以包含也可以省略，且 $\Sigma_p$ 的特征值恰属于这些位置；令 $P_{j,p}$ 是其对应正交投影，秩比例趋于 $w_j$。取 $S$ 的一组规范正交特征向量 $u_i$、特征值 $\lambda_i$，定义总体第 $j$ 组贡献的非负谱测度
$$
\mu_{j,n}=\frac1p\sum_{i=1}^p\langle u_i,P_{j,p}u_i\rangle\,\delta_{\lambda_i}.
$$
它不依赖重根特征空间中所选正交基，因为同一特征值处权重的总和是两个投影乘积的迹。总质量为 $\operatorname{tr}_p P_{j,p}$，且相加得到 $\nu_n$。

**推论 115.4（总体组谱密度与份额）。** $\mu_{j,n}$ 几乎必然弱收敛于非负有限测度 $\mu_j$，其 Stieltjes 变换满足
$$
\int\frac{d\mu_j(\lambda)}{\lambda-z}
=-\frac{w_j}{z(1+a_j v(z))}.
\tag{115.6}
$$
对任意正实轴开区间，若伴随 $v(x+i0)$ 有连续有限的边界值且其虚部处处严格正（并在任意紧子区间上一致有界且连续延伸至上侧边界），则该区间内 $\mu_j$ 有连续密度，满足
$$
f_j(x)=\frac{w_j a_j\,\operatorname{Im}v(x+i0)}{\pi x\,|1+a_j v(x+i0)|^2},\qquad
\frac{f_j(x)}{f_\nu(x)}
=\frac{\gamma w_j a_j}{x\,|1+a_j v(x+i0)|^2}.
\tag{115.7}
$$

**证明。** 选取连续函数 $f$，在总体各个互异特征值 $a_i$ 处取 $f(a_i)=\mathbf1_{\{i=j\}}$，即可使 $f(\Sigma_p)=P_{j,p}$。其经验加权测度负轴变换为 $\operatorname{tr}_p P_{j,p}R$，由 (115.4) 对所有正有理 $s$ 同时在概率一事件上趋于 $w_j/[s(1+a_j v_s)]$。由 $0\le\mu_{j,n}\le\nu_n$ 和定理 114.4 的紧性，得到加权测度紧性（总质量也收敛）。任何弱子列极限的负轴变换都等于所给表达式，由解析恒等定理和 Stieltjes 反演给唯一测度。右边 (115.6) 在上半平面解析：$z$ 非零，且 $\operatorname{Im}v>0$ 导致 $1+a_jv$ 非零；在负轴邻域也解析且在负实轴有前述值，因为 $v_s>0$。因此由同一解析恒等定理得到全上半平面表达式。

最后在题设区间上，若 $a_j>0$、$\operatorname{Im}v>0$，分母不为零；$a_j=0$ 时分母也恒为一。取 (115.6) 的边界虚部除以 $\pi$，因局部连续有界的边界值可通过 Stieltjes 反演识别实际密度，得到 (115.7) 第一式。对正谱区间，伴随谱质量是样本谱的 $\gamma$ 倍，故 $f_\nu=(\pi\gamma)^{-1}\operatorname{Im}v>0$，除以此密度即得份额公式。证毕。

例如零总体方向 $a_j=0$ 的测度由 (115.6) 是 $w_j\delta_0$，对任意正样本谱带完全没有贡献，这是样本矩阵在该空间恒零的几何事实。一般不同非零总体方向在一段正连续谱带上的份额可随 $x$ 改变；公式 (115.7) 给的是附近一群特征向量的平均平方投影份额，而非断言每个单独特征向量都精确满足该比例。

## 习题

[查看本章题解](SOLUTIONS.md#第一百一十五章)

<div data-mb-exercise="ch115-ex01">

**习题 115.1。** 设总体谱 $H=\delta_a$，$a>0$。由 (115.4) 求样本负轴预解式迹与伴随变换 $v_s$ 的关系，并说明它与 (112.2) 的两种谱归一化关系是否一致。

</div>

<div data-mb-exercise="ch115-ex02">

**习题 115.2。** 设 $H=\frac12\delta_0+\frac12\delta_2$、$\gamma=1$、$s=1$。求 (115.5) 的正根 $v_s$，再计算加权迹 $\lim\operatorname{tr}_p\Sigma_p(S+I)^{-1}$ 与普通归一化迹的极限。

</div>

<div data-mb-exercise="ch115-ex03">

**习题 115.3。** 在正连续谱带上令 $v(x+i0)=u+iy$，$y>0$。直接将其代入 (112.5)，证明 $x=\gamma\sum_jw_j a_j/|1+a_jv|^2$，从而独立核对 (115.7) 的各总体组份额之和为一。

</div>

<div data-mb-exercise="ch115-ex04">

**习题 115.4。** 总体只有两组正特征值 $a_1=1,a_2=3$，且权重相等。若某正谱位置的边界伴随变换恰为 $v=i/2$，求两组在该位置的相对份额比；明确这个比值是否需要知道 $\gamma$ 的数值。

</div>

<div data-mb-exercise="ch115-ex05">

**习题 115.5。** 证明有限维加权谱测度 $\mu_{j,n}$ 不依赖重根特征空间内的特征向量基；再说明为什么 (115.7) 不能直接给出某个单独样本特征向量的总体方向重叠极限。

</div>
