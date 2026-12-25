# 第四十章　背景曲线和主系数从同一批数据学，怎样让误差条可信

上一章的得分对背景预测的一阶误差不敏感，但若背景曲线在自己的训练点上过分贴合，它仍可能把想比较的残差全部吃掉。交叉拟合让每条记录只用没有见过它的背景预测；配合二阶误差恒等式，就能说明为何背景曲线不必有参数估计那么快，主系数却仍能用平方根样本量作推断。

## 40.1 每条记录都只使用训练折以外的预测

设独立同分布观测 $(Y_i,D_i,X_i)$ 满足[上一章](39_partially_linear_regression_and_orthogonal_scores.md)的（39.1），$v=\mathbb E[(D-m(X))^2]>0$，并假设 $Y,D$ 有统一常数上界（绝对值）。将编号事前分为固定个数的折 $I_1,\ldots,I_K$，各折大小占比下界为正；分折也可用独立于数据的随机化。用第 $k$ 折之外的观测训练 $\widehat m_k,\widehat \ell_k$，并将二者裁到 $D,Y$ 的有界范围中。对 $i\in I_k$ 定义
$$
 \widehat V_i=D_i-\widehat m_k(X_i),\qquad
 \widehat U_i=Y_i-\widehat\ell_k(X_i),\qquad
 \widehat v=n^{-1}\sum_i\widehat V_i^2 .
$$
估计量定义为
$$
 \widehat\theta=\frac{\sum_i\widehat V_i\widehat U_i}{\sum_i\widehat V_i^2}
 \tag{40.1}
$$
（若分母为零，暂取任意固定值）。这是一条残差回归斜率，不是分别对各折比率作简单平均。裁到有界范围不会增加对相应条件均值的点态误差，因为真条件均值就在该范围。

## 40.2 平方根速率只要求背景误差的乘积够小

以下函数范数 $\|\cdot\|_2$ 都是相对真实背景 $X$ 的分布计算，对已训练函数而言是随机量。记
$$
 a_k=\widehat m_k-m,\qquad b_k=\widehat\ell_k-\ell.
$$

**定理 40.1（交叉拟合残差斜率的渐近线性）。** 假设固定折上的误差满足
$$
 \max_k(\|a_k\|_2+\|b_k\|_2)=o_{\mathbb P}(1),\qquad
 \max_k\{\|a_k\|_2\|b_k\|_2+\|a_k\|_2^2\}
          =o_{\mathbb P}(n^{-1/2}).
 \tag{40.2}
$$
令 $V_i=D_i-m(X_i)$、$\varepsilon_i=Y_i-\theta_0D_i-g(X_i)$。则 $\widehat v\to v$ 依概率，且
$$
 \sqrt n(\widehat\theta-\theta_0)
 =\frac{1}{v\sqrt n}\sum_{i=1}^n V_i\varepsilon_i+o_{\mathbb P}(1)
 \ \Longrightarrow\ N(0,\sigma^2),\qquad
 \sigma^2=\frac{\mathbb E[V^2\varepsilon^2]}{v^2}.
 \tag{40.3}
$$

**证明。** 先看一折 $I_k$。给定该折之外的训练数据，$\widehat m_k,\widehat \ell_k$ 固定，而该折中的观测独立同分布且保持原律。真系数处，每个得分为 $\widehat V_i(\widehat U_i-\theta_0\widehat V_i)$，与 $V_i\varepsilon_i$ 的差为
$$
 -a_k(X_i)\varepsilon_i-V_i b_k(X_i)+\theta_0V_i a_k(X_i)
       +a_k(X_i)b_k(X_i)-\theta_0 a_k(X_i)^2 .
 \tag{40.4}
$$
条件均值恰是上一章的 $\mathbb E[ a_k(X)b_k(X)]-\theta_0\|a_k\|_2^2$（给定训练后对一份新观测取均值），由（40.2）在每折都是 $o_{\mathbb P}(n^{-1/2})$。由于读数、真条件均值及预测均有界，$V_i,\varepsilon_i$ 也有界，故（40.4）的条件二阶矩至多 $C(\|a_k\|_2+\|b_k\|_2)^2$，其中 $C$ 不随折和 $n$ 变。用条件 Chebyshev 控制该折中心化平均：例如先在训练事件 $\|a_k\|_2+\|b_k\|_2\le\eta$ 上取条件概率，则乘 $\sqrt n$ 后超过给定阈值的概率由常数乘 $\eta^2$ 控制，因为 $n/|I_k|$ 有界。训练事件的补概率趋零，再令 $\eta\downarrow0$，得到该折的中心化平均是 $o_{\mathbb P}(n^{-1/2})$。

相加时不需要不同折的估计误差独立：折数固定，逐折的依概率上界可用并集界合并。因此真系数处全样本平均得分等于 $n^{-1}\sum_i V_i\varepsilon_i+o_{\mathbb P}(n^{-1/2})$。同理 $\widehat V_i^2-V_i^2$ 的绝对值由常数乘 $|a_k(X_i)|$ 控制，给定训练后其期望趋零，逐折条件 Markov 界说明平均差趋零；清洁的 $n^{-1}\sum_i V_i^2$ 又由大数定律趋 $v$。所以分母非零的概率趋一，且由（40.1）精确得到 $\widehat\theta-\theta_0$ 等于真系数处平均得分除以 $\widehat v$。$V\varepsilon$ 均值零且有界，普通中心极限定理与 Slutsky 定理给（40.3）。若 $\sigma^2=0$，最后一项按退化到零的分布理解。

两份背景函数各以严格快于 $n^{-1/4}$ 的 $L^2$ 速率收敛，足以满足（40.2）；也允许一份明显更快、另一份略慢，只要两项二阶条件分别成立。仅看乘积项还不够，因为这种残差得分还有 $m$ 的平方误差。

## 40.3 不合并噪声的标准误差

条件方差 $\mathbb E[\varepsilon^2\mid D,X]$ 可依背景和 $D$ 变化，故不必假定剩余噪声在各背景中一样大。用同一批交叉拟合残差给出
$$
 \widehat\psi_i=\widehat V_i(\widehat U_i-\widehat\theta\widehat V_i),\qquad
 \widehat\sigma^2=\frac{n^{-1}\sum_i\widehat\psi_i^2}{\widehat v^2}.
 \tag{40.5}
$$

**推论 40.2（方差估计与区间）。** 在定理 40.1 的条件下，$\widehat\sigma^2\to\sigma^2$ 依概率。若 $\sigma^2>0$，则用标准正态的 $1-\alpha/2$ 分位数乘 $\widehat\sigma/\sqrt n$，在 $\widehat\theta$ 两边加减，得到渐近覆盖为 $1-\alpha$ 的区间。

**证明。** 定理给 $\widehat\theta\to\theta_0$。在 $\widehat\theta$ 落在某个固定有界区间的事件上，$\widehat\psi_i$ 与 $V_i\varepsilon_i$ 都有统一上界（绝对值）。由（40.4）及改变系数的项 $-(\widehat\theta-\theta_0)\widehat V_i^2$，两者绝对差至多常数乘 $|a_k(X_i)|+|b_k(X_i)|+|\widehat\theta-\theta_0|$。给定训练作期望，再按折应用条件 Markov 界，前两项的全体平均趋零；第三项由一致性趋零。故两者平方的样本均值之差也趋零。又由大数定律 $n^{-1}\sum_i(V_i\varepsilon_i)^2$ 趋向 $\mathbb E[V^2\varepsilon^2]$，而 $\widehat v^2\to v^2>0$，得方差一致。结合（40.3）后用 Slutsky 定理得到所述区间覆盖。

如果条件误差方差恰好为常数 $\tau^2$，则 $\mathbb E[V^2\varepsilon^2]=\tau^2v$，简化为 $\sigma^2=\tau^2/v$。一般情形仍应保留（40.5）的乘积平方，不能只估一个全局残差方差然后机械地套用同方差公式。

## 40.4 为什么总体预测误差小仍不能在训练点上验收

设 $X$ 连续分布。一个极端预测器可在每个训练点 $X_i$ 处把 $\widehat m(X_i)$ 强设为 $D_i$，而在其他点保持已知的真函数 $m$。在给定训练样本后，由于一份新背景命中这有限个点的概率为零，它的总体 $L^2$ 误差是零；但如果再把它用在训练点上，所有 $\widehat V_i$ 恰为零，斜率分母也为零。定理 40.1 用到训练外观测的独立性，正是为了将总体预测误差转化为所用样本的残差误差。这个反例只说明不能单凭总体误差条件去证明同样本拟合的结论；不是说任何可控的同样本拟合都一定失败。

## 习题

<div data-mb-exercise="ch40-ex01">

**练习 40.1。** 比较两种背景误差速率：第一种 $\|a_k\|_2=O_{\mathbb P}(n^{-0.30})$、$\|b_k\|_2=O_{\mathbb P}(n^{-0.23})$；第二种 $\|a_k\|_2=O_{\mathbb P}(n^{-0.20})$、$\|b_k\|_2=O_{\mathbb P}(n^{-0.40})$。若折数固定，哪些速率足以推出（40.2）？

</div>

<div data-mb-exercise="ch40-ex02">

**练习 40.2。** 若 $D$ 在每个背景下都是成功率 $1/2$ 的 Bernoulli，且条件误差方差 $\mathbb E[\varepsilon^2\mid D,X]$ 恒为 4，求（40.3）的极限方差。

</div>

<div data-mb-exercise="ch40-ex03">

**练习 40.3。** 用本章末尾的连续背景例说明，总体 $L^2$ 误差为零和同样本残差为零为何可以同时成立。若只在训练折的点修改预测，为什么独立验证折几乎处处不会撞到这些改点？

</div>

<div data-mb-exercise="ch40-ex04">

**练习 40.4。** 一份交叉拟合数据有 $n=400,\widehat\theta=1.5,\widehat v=1/4$，且 $n^{-1}\sum_i\widehat\psi_i^2=1$。用 $1.96$ 作标准正态分位数，计算（40.5）给出的 $95\%$ 区间。

</div>

<div data-mb-exercise="ch40-ex05">

**练习 40.5。** 若折数为固定的三，且每折中心化误差（乘 $\sqrt n$ 后）依概率趋零，证明它们按折样本比例加权后的和也依概率趋零。证明是否需要三个训练集相互独立？

</div>
