# #h-938483eeaf87cb86 单谱矩阵的伴随谱投影展开

习题 #h-144b5bc519e90e25：设复方阵 $A$ 有与其阶数同样多的两两不同的特征值 $\lambda_i$。使用 $P_i=p_A'(\lambda_i)^{-1}\operatorname{adj}(\lambda_i I-A)$，证明单位阵、$A$ 及任意矩阵多项式的谱投影展开。

解答 #h-f6300275ba1401b6（对应 @h-144b5bc519e90e25）：这些特征值穷尽谱且都是单根，其一维特征空间的和为全空间。$P_i$ 在对应特征空间上为恒等，在其余特征空间上为零。逐一比较作用即得 $\sum_iP_i=I$、$A=\sum_i\lambda_iP_i$ 和 $f(A)=\sum_i f(\lambda_i)P_i$。

原题 `ch200-ex05` 与同册解答 `ch200-ex05-answer` 配对。
