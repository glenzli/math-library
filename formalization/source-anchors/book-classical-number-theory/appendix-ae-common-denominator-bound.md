# #h-da6ec2f148fbc2c2 公共分母的指数上界

引理 #h-d924fee22938df2b。对实际公共分母 \(D_n=\operatorname{lcm}(1,\ldots,n)\)，有 \(D_n\le4^n\)。对每个素数逐一检查素幂：若其不大于较长半便已由 \(D_{\lceil n/2\rceil}\) 提供；否则去掉一层素数后进入较长半，剩余一层由二项式系数的相应进位提供。故 \(D_n\mid D_{\lceil n/2\rceil}\binom n{\lfloor n/2\rfloor}\)。中央二项式界 \(\binom n{\lfloor n/2\rfloor}\le4^{\lfloor n/2\rfloor}\) 由偶数/奇数情形的现有二项式界得到，最后强归纳。
