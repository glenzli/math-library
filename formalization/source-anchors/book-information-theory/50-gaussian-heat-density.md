# #h-54974de7bce2ece3 高斯密度沿热流的熵与 Fisher 信息

习题 #h-125e6e0122bf3528。求一维非退化高斯加入独立高斯噪声后的熵、Fisher 信息和熵导数。

解答 #h-29c9d6b063c76a0e（对应 @h-125e6e0122bf3528）。方差为 $\sigma^2+t$，score 为 $-(x-\mu)/(\sigma^2+t)$。熵为 $\tfrac12\log(2\pi e(\sigma^2+t))$，Fisher 信息为 $1/(\sigma^2+t)$。熵导数为 Fisher 信息的一半，零时取右导数。

习题 #h-49d08dd4271770a9。求协方差 $\operatorname{diag}(1,4)$ 的二维高斯沿热流的熵和 Fisher 信息，并核对零时 Fisher 下界。

解答 #h-27e66a5d663e99c7（对应 @h-49d08dd4271770a9）。加噪后两方差为 $1+t,4+t$，熵为 $\log(2\pi e)+\tfrac12\log[(1+t)(4+t)]$，Fisher 信息为 $1/(1+t)+1/(4+t)$。零时 $5/4>4/5$，且两个 score 斜率不同。
